{-# LANGUAGE DataKinds, FlexibleContexts, GADTs, RankNTypes, ScopedTypeVariables #-}
-- Retain the typed source DAG once, pruning at existing Bitcoin jets only.
-- This avoids expanding the same large term for each of the 40 overlays.
module JetDiscovery.Followup.ImpactGraph (Graph, evaluateGraph, fingerprints, names) where

import Prelude hiding (take, drop, fail)
import qualified Prelude as P
import Control.Monad.State.Strict (get, put, runState)
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import qualified Data.Sequence as Q
import Data.List (isPrefixOf)
import Simplicity.Programs.Word (ConstWord(..))
import Simplicity.CoreJets (ConstWordContent(..))
import Simplicity.Digest (Hash256)
import Simplicity.MerkleRoot (IdentityRoot, identityHash, hiddenRoot)
import Simplicity.Bitcoin.Term
import qualified Simplicity.Bitcoin.Inference as I
import qualified Simplicity.Bitcoin.JetType as J
import qualified Simplicity.Bitcoin.Jets as B

import Simplicity.Weight (milliWeight)
import JetDiscovery.Profile
import JetDiscovery.JetSets
import JetDiscovery.Followup.ZkOverlay

type Match = ConstWord
data Graph a b = Graph { root :: !(IdentityRoot a b), matcher :: !(Match a b), node :: Node }
type Term a = I.UntypedTermF (SomeArrow B.JetType) UntypedValue a
data Node = Node Hash256 (Maybe SomeCandidate) (Term Node)

registry = candidateRegistry zkCandidates
names = [candName c | SomeCandidate c <- zkCandidates]

-- Use the same precedence, typed identity and untyped terms as Bitcoin.Dag.
mk :: (TyC a, TyC b) => IdentityRoot a b -> Match a b -> Term Node -> Graph a b
mk ir m term = Graph ir m (Node key candidate body)
 where
  key = identityHash ir
  (candidate,body) = case M.lookup key B.jetMap of
    Just j -> (Nothing, I.uJet j)
    Nothing -> case m of
      ConstWord w v -> (Nothing, I.uJet (SomeArrow (B.ConstWordJet (ConstWordContent w v))))
      _ -> (M.lookup key registry, term)

instance Core Graph where
  iden = mk iden iden I.uIden
  unit = mk unit unit I.uUnit
  comp a b = mk (comp (root a) (root b)) (comp (matcher a) (matcher b)) (I.uComp (node a) (node b))
  pair a b = mk (pair (root a) (root b)) (pair (matcher a) (matcher b)) (I.uPair (node a) (node b))
  match a b = mk (match (root a) (root b)) (match (matcher a) (matcher b)) (I.uCase (node a) (node b))
  take a = mk (take (root a)) (take (matcher a)) (I.uTake (node a))
  drop a = mk (drop (root a)) (drop (matcher a)) (I.uDrop (node a))
  injl a = mk (injl (root a)) (injl (matcher a)) (I.uInjl (node a))
  injr a = mk (injr (root a)) (injr (matcher a)) (I.uInjr (node a))

hidden h = Node (hiddenRoot h) Nothing (I.uHidden h)
instance Assert Graph where
  assertl a h = mk (assertl (root a) h) (assertl (matcher a) h) (I.uCase (node a) (hidden h))
  assertr h a = mk (assertr h (root a)) (assertr h (matcher a)) (I.uCase (hidden h) (node a))
  fail b = mk (fail b) (fail b) (I.uFail b)
instance Primitive Graph where
  primitive p = mk (primitive p) NotConstWord (error "unmatched primitive")
instance Witness Graph where
  witness w = mk (witness w) (witness w) (I.uWitness (untypedValue w))
instance Delegate Graph where
  disconnect a b = mk (disconnect (root a) (root b)) (disconnect (matcher a) (matcher b)) (I.uDisconnect (node a) (node b))
instance Jet Graph where
  -- JetDag discards marks and rematches specifications. Intern by the
  -- transparent typed root so a marked and an unmarked copy share the
  -- same substituted term. No candidate may hide an existing Bitcoin jet.
  jet _ t = t
instance Simplicity Graph

-- Use the standard route jet instance to preserve candidate types during
-- inference. A fresh pass after each substitution permits widths to change.
linear allowed start = (dag, found)
 where
  (_, (_,dag,found)) = runState (visit start) (M.empty, Q.empty, S.empty)
  visit (Node key candidate body) = do
    (seen,_,_) <- get
    case M.lookup key seen of
      Just i -> pure i
      Nothing -> do
        term <- case candidate of
          Just (SomeCandidate c) | allowed (candName c) -> pure (I.uJet (SomeArrow (Route (ZCand c))))
          _ -> either error pure (I.jetData (\(SomeArrow j) -> Right (SomeArrow (Route (ZKnown j)))) body) >>= traverse visit
        (prev,ts,cs) <- get
        let i = toInteger (Q.length ts)
            cs' = case candidate of
              Just (SomeCandidate c) -> S.insert (candName c) cs
              Nothing -> cs
        put (M.insert key i prev, ts Q.|> fmap (i -) term, cs')
        pure i

evaluateGraph :: (TyC a, TyC b) => Graph a b -> (Integer, Integer, [(String,Integer,Integer,Integer)])
evaluateGraph g = (native, combined, map scenario (S.toList found))
 where
  (base,found) = linear (const False) (node g)
  label :: Route "existing" x y -> String
  label (Route (ZKnown _)) = "known"
  label (Route (ZCand c)) = "cand:" ++ candName c
  cost dag = case I.typeInference g dag of
    Left e -> error e
    Right typed -> let ns = profile label (\j -> milliWeight (J.jetCost j)) (const Nothing) typed
                       matches = filter (isPrefixOf "jet:cand:" . niKind) ns
                   in (niTotal (last ns), P.sum (map niMult matches), toInteger (length matches))
  (native,_,_) = cost base
  combined | S.null found = native
           | otherwise = let (c,_,_) = cost (fst (linear (const True) (node g))) in c
  scenario name = let (c,m,n) = cost (fst (linear (==name) (node g))) in (name,c,m,n)

-- Native CMR of each candidate after Bitcoin substitution. The same CMR
-- must occur in the native node profile for a typed candidate to match.
fingerprints = [(candName c, show (cmr spec)) | SomeCandidate c@(Candidate _ _ spec) <- zkCandidates]
 where
  cmr :: (TyC a, TyC b) => Graph a b -> Hash256
  cmr g = case I.typeInference g (fst (linear (const False) (node g))) of
    Left e -> error e
    Right typed -> niCmr (last (profile (const "" :: Route "existing" x y -> String) (milliWeight . J.jetCost) (const Nothing) typed))
