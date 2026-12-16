{-# LANGUAGE DataKinds, GADTs, KindSignatures, RankNTypes, ScopedTypeVariables, TypeFamilies, UndecidableInstances #-}
-- | Supplementary what-if overlay for the zero-knowledge follow-up.
--
-- The frozen registry ("JetDiscovery.Candidates.Registry") and overlay
-- ("JetDiscovery.WhatIf") are hash-pinned and unchanged. This module adds the
-- wide-integer and field candidates of followup/ZK-GOAL.md beside the frozen
-- ones and prices a term under a /route/: every existing Bitcoin jet plus a
-- named subset of candidates. Candidates are matched by the identity Merkle
-- root of their specification, exactly as in the frozen overlay.
--
-- Every candidate price is an ESTIMATE ('zkCandidateInfo'). Frozen candidates
-- use their benchmark-calibrated price from reports/C-BENCHMARKS.md; new ones
-- are scaled from those prices or from existing jet benchmarks, as stated.
module JetDiscovery.Followup.ZkOverlay
  ( ZkJet(..), Route(..), ZkInfo(..), zkCandidateInfo, zkCandidates, newCandidateNames
  , routeMembers, routeNames, routeCost, routeCostOcc
  ) where


import Control.Applicative ((<|>))
import Control.Arrow (runKleisli)
import Control.Monad.Trans.Reader (runReaderT)
import qualified Data.Map as Map
import Data.Proxy (Proxy(..))
import Data.Type.Equality ((:~:)(Refl))
import GHC.TypeLits (Symbol, KnownSymbol, SomeSymbol(..), someSymbolVal, symbolVal)

import Simplicity.Digest (Hash256)
import Simplicity.MerkleRoot (IdentityRoot, identityHash)
import Simplicity.Tensor (Product(..))
import Simplicity.Ty (TyC, someArrowMap, reifyArrow, equalTyReflect)
import qualified Simplicity.Programs.Arith as Arith
import Simplicity.Bitcoin.Benchmarks (cost)
import qualified Simplicity.Bitcoin.JetType as JT
import qualified Simplicity.Bitcoin.Jets as Jets
import qualified Simplicity.Bitcoin.Dag as D
import qualified Simplicity.Bitcoin.Term as Term
import Simplicity.Ty.Word (word256, word512, word1024)
import Simplicity.Weight (Weight, milli, milliWeight)

import JetDiscovery.Cost (TermWeight, milliWeigh)
import JetDiscovery.JetSets (Candidate(..), SomeCandidate(..))
import JetDiscovery.Profile (profile, niKind, niMult)
import qualified JetDiscovery.Candidates.Registry as Frozen
import JetDiscovery.Followup.ZkField (modMulSpec, modAddSpec, modSubSpec)
import JetDiscovery.Followup.Bls12381 (blsFpMulSpec, blsFrMulSpec)

data ZkInfo = ZkInfo { ziName :: String, ziCost :: Weight, ziMethod :: String }

-- | Benchmark-calibrated prices of frozen candidates (reports/data/candidate-bench-prices.tsv).
benchMwu :: [(String, Integer)]
benchMwu =
  [ ("bn254_fp_multiply", 319), ("div_mod_256", 260), ("div_mod_512", 464)
  , ("multiply_128", 132), ("multiply_256", 236) ]

bench :: String -> Weight
bench n = milli (maybe (error ("no bench price " ++ n)) id (lookup n benchMwu))

-- | New candidates: name, ESTIMATE price, method.
newInfo :: [ZkInfo]
newInfo =
  [ ZkInfo "full_add_256" (4 * cost "FullAdd64") "ESTIMATE: 4 x FullAdd64 benchmark (four 64-bit limbs with carry)"
  , ZkInfo "full_subtract_256" (4 * cost "FullSubtract64") "ESTIMATE: 4 x FullSubtract64 benchmark"
  , ZkInfo "lt_256" (4 * cost "Lt64") "ESTIMATE: 4 x Lt64 benchmark"
  , ZkInfo "full_add_512" (8 * cost "FullAdd64") "ESTIMATE: 8 x FullAdd64 benchmark"
  , ZkInfo "full_subtract_512" (8 * cost "FullSubtract64") "ESTIMATE: 8 x FullSubtract64 benchmark"
  , ZkInfo "lt_512" (8 * cost "Lt64") "ESTIMATE: 8 x Lt64 benchmark"
  , ZkInfo "full_multiply_512" (4 * bench "multiply_256") "ESTIMATE: 4 x multiply_256 C-benchmark price (64 instead of 16 limb products)"
  , ZkInfo "mod_multiply_256" (bench "multiply_256" + bench "div_mod_512") "ESTIMATE: multiply_256 + div_mod_512 C-benchmark prices (product, then Knuth division)"
  , ZkInfo "mod_multiply_512" (4 * bench "multiply_256" + 4 * bench "div_mod_512") "ESTIMATE: full_multiply_512 estimate + 4 x div_mod_512 C-benchmark price for a 1024-by-512-bit Knuth division"
  , ZkInfo "mod_add_256" (4 * cost "FullAdd64" + 4 * cost "FullSubtract64") "ESTIMATE: full_add_256 + full_subtract_256 estimates"
  , ZkInfo "mod_subtract_256" (4 * cost "FullAdd64" + 4 * cost "FullSubtract64") "ESTIMATE: full_add_256 + full_subtract_256 estimates"
  , ZkInfo "mod_add_512" (8 * cost "FullAdd64" + 8 * cost "FullSubtract64") "ESTIMATE: full_add_512 + full_subtract_512 estimates"
  , ZkInfo "mod_subtract_512" (8 * cost "FullAdd64" + 8 * cost "FullSubtract64") "ESTIMATE: full_add_512 + full_subtract_512 estimates"
  , ZkInfo "bls12_381_fp_multiply" (milli (319 * 9 `div` 4 :: Integer)) "ESTIMATE: bn254_fp_multiply C-benchmark price x (6/4)^2 for 6-limb instead of 4-limb CIOS Montgomery"
  , ZkInfo "bls12_381_fr_multiply" (bench "bn254_fp_multiply") "ESTIMATE: bn254_fp_multiply C-benchmark price (same 4-limb Montgomery work)"
  , ZkInfo "full_multiply_256" (bench "multiply_256") "ESTIMATE: multiply_256 C-benchmark price; the two added 256-bit words are negligible next to 16 limb products"
  , ZkInfo "div_mod_1024" (4 * bench "div_mod_512") "ESTIMATE: 4 x div_mod_512 C-benchmark price (schoolbook division over twice the limbs)"
  ]

newCandidateNames :: [String]
newCandidateNames = map ziName newInfo

-- | Frozen candidates keep their names and specifications; those with a C
-- benchmark take the calibrated price, the rest their frozen ESTIMATE.
zkCandidateInfo :: [ZkInfo]
zkCandidateInfo = newInfo ++
  [ ZkInfo (Frozen.ciName c) (maybe (Frozen.ciCost c) (const (bench (Frozen.ciName c))) (lookup (Frozen.ciName c) benchMwu))
           (maybe (Frozen.ciMethod c) (const "ESTIMATE: C-benchmark price, reports/C-BENCHMARKS.md") (lookup (Frozen.ciName c) benchMwu))
  | c <- Frozen.candidateInfo ]

priceOf :: String -> Weight
priceOf n = head ([ ziCost z | z <- zkCandidateInfo, ziName z == n ] ++ [error ("no candidate " ++ n)])

zkCandidates :: [SomeCandidate]
zkCandidates =
  [ SomeCandidate (Candidate "full_add_256" (priceOf "full_add_256") (Arith.full_add word256))
  , SomeCandidate (Candidate "full_subtract_256" (priceOf "full_subtract_256") (Arith.full_subtract word256))
  , SomeCandidate (Candidate "lt_256" (priceOf "lt_256") (Arith.lt word256))
  , SomeCandidate (Candidate "full_add_512" (priceOf "full_add_512") (Arith.full_add word512))
  , SomeCandidate (Candidate "full_subtract_512" (priceOf "full_subtract_512") (Arith.full_subtract word512))
  , SomeCandidate (Candidate "lt_512" (priceOf "lt_512") (Arith.lt word512))
  , SomeCandidate (Candidate "full_multiply_512" (priceOf "full_multiply_512") (Arith.full_multiply word512))
  , SomeCandidate (Candidate "mod_multiply_256" (priceOf "mod_multiply_256") (modMulSpec word256))
  , SomeCandidate (Candidate "mod_multiply_512" (priceOf "mod_multiply_512") (modMulSpec word512))
  , SomeCandidate (Candidate "mod_add_256" (priceOf "mod_add_256") (modAddSpec word256))
  , SomeCandidate (Candidate "mod_subtract_256" (priceOf "mod_subtract_256") (modSubSpec word256))
  , SomeCandidate (Candidate "mod_add_512" (priceOf "mod_add_512") (modAddSpec word512))
  , SomeCandidate (Candidate "mod_subtract_512" (priceOf "mod_subtract_512") (modSubSpec word512))
  , SomeCandidate (Candidate "bls12_381_fp_multiply" (priceOf "bls12_381_fp_multiply") blsFpMulSpec)
  , SomeCandidate (Candidate "bls12_381_fr_multiply" (priceOf "bls12_381_fr_multiply") blsFrMulSpec)
  , SomeCandidate (Candidate "full_multiply_256" (priceOf "full_multiply_256") (Arith.full_multiply word256))
  , SomeCandidate (Candidate "div_mod_1024" (priceOf "div_mod_1024") (Arith.div_mod word1024))
  ] ++ [ SomeCandidate (Candidate n (priceOf n) s) | SomeCandidate (Candidate n _ s) <- Frozen.candidates ]

{-# NOINLINE zkMap #-}
zkMap :: Map.Map Hash256 SomeCandidate
zkMap = Map.fromList [ (identityHash (imr c), sc) | sc@(SomeCandidate c) <- zkCandidates ]
 where
  imr :: (TyC a, TyC b) => Candidate a b -> IdentityRoot a b
  imr (Candidate _ _ spec) = spec

-- Routes --------------------------------------------------------------------------

-- | The candidates a route may use, beside every existing jet.
routeMembers :: String -> [String]
routeMembers r = case r of
  "existing" -> []
  "u256-mul" -> ["multiply_256"]
  "u256" -> ["multiply_256", "full_add_256", "full_subtract_256", "lt_256"]
  "u256-div" -> ["multiply_256", "div_mod_512"]
  "u512-mul" -> ["full_multiply_512"]
  "u512" -> ["full_multiply_512", "full_add_512", "full_subtract_512", "lt_512"]
  "modmul-256" -> ["mod_multiply_256"]
  "modmul-256+addsub" -> ["mod_multiply_256", "mod_add_256", "mod_subtract_256"]
  "modmul-512" -> ["mod_multiply_512"]
  "modmul-512+addsub" -> ["mod_multiply_512", "mod_add_512", "mod_subtract_512"]
  "bn254-fp" -> ["bn254_fp_multiply"]
  "bn254-fp+addsub" -> ["bn254_fp_multiply", "mod_add_256", "mod_subtract_256"]
  "bls-fp" -> ["bls12_381_fp_multiply"]
  "bls-fp+addsub" -> ["bls12_381_fp_multiply", "mod_add_512", "mod_subtract_512"]
  "bls-fr" -> ["bls12_381_fr_multiply"]
  "bls-fr+addsub" -> ["bls12_381_fr_multiply", "mod_add_256", "mod_subtract_256"]
  -- The u256 and u512 sets as proposed for Simplicity (full_add, full_subtract,
  -- full_multiply, div_mod, lt at both widths), then with the 1024-bit
  -- division a plain BLS12-381 reduction needs, then with fused modular add/sub.
  "proposal" -> proposal
  "proposal+div1024" -> proposal ++ ["div_mod_1024"]
  "proposal+div1024+addsub" -> proposal ++ ["div_mod_1024", "mod_add_256", "mod_subtract_256", "mod_add_512", "mod_subtract_512"]
  _ -> error ("unknown route " ++ r)
 where
  proposal = [ "full_add_256", "full_subtract_256", "full_multiply_256", "div_mod_256", "lt_256"
             , "full_add_512", "full_subtract_512", "full_multiply_512", "div_mod_512", "lt_512" ]

routeNames :: [String]
routeNames = [ "existing", "u256-mul", "u256", "u256-div", "u512-mul", "u512", "modmul-256", "modmul-256+addsub"
             , "modmul-512", "modmul-512+addsub", "bn254-fp", "bn254-fp+addsub", "bls-fp", "bls-fp+addsub", "bls-fr", "bls-fr+addsub"
             , "proposal", "proposal+div1024", "proposal+div1024+addsub" ]

data ZkJet a b = ZKnown (Jets.JetType a b) | ZCand (Candidate a b)

newtype Route (r :: Symbol) a b = Route (ZkJet a b)

instance KnownSymbol r => JT.JetType (Route r) where
  type MatcherInfo (Route r) = Product (JT.MatcherInfo Jets.JetType) IdentityRoot
  specification (Route (ZKnown j)) = JT.specification j
  specification (Route (ZCand (Candidate _ _ spec))) = spec
  implementation (Route (ZKnown j)) = JT.implementation j
  implementation (Route (ZCand (Candidate _ _ spec))) = flip $ runReaderT . runKleisli spec
  matcher (Product mk ir) = (Route . ZKnown <$> JT.matcher mk) <|> lookupCand
   where
    allowed = routeMembers (symbolVal (Proxy :: Proxy r))
    lookupCand = do
      SomeCandidate c <- Map.lookup (identityHash ir) zkMap
      let (ira, irb) = reifyArrow ir
          (ca, cb) = reifyArrow (specOf c)
      if candName c `elem` allowed then
        case (equalTyReflect ira ca, equalTyReflect irb cb) of
          (Just Refl, Just Refl) -> Just (Route (ZCand c))
          _ -> Nothing
      else Nothing
  getJetBit abort next = someArrowMap (Route . ZKnown) <$> JT.getJetBit abort next
  putJetBit (Route (ZKnown j)) = JT.putJetBit j
  putJetBit (Route (ZCand _)) = error "Route: candidate jets have no serialization"
  jetCost (Route (ZKnown j)) = JT.jetCost j
  jetCost (Route (ZCand c)) = candCost c

specOf :: (TyC a, TyC b) => Candidate a b -> IdentityRoot a b
specOf (Candidate _ _ spec) = spec

-- | Static cost bound (milliWU) of a typed arrow under a route.
routeCost :: (TyC a, TyC b) => String -> (forall term. (Term.Simplicity term, Term.Primitive term) => term a b) -> Integer
routeCost r t = fst (routeCostOcc r t)

-- | Static cost bound and, per candidate, its multiplicity on the worst path.
routeCostOcc :: forall a b. (TyC a, TyC b) => String -> (forall term. (Term.Simplicity term, Term.Primitive term) => term a b) -> (Integer, [(String, Integer)])
routeCostOcc r t = case someSymbolVal r of
  SomeSymbol (_ :: Proxy s) ->
    let jetted = D.jetSubst (t :: D.JetDag (Route s) a b)
        total = milliWeigh (Jets.unwrap jetted :: TermWeight a b)
        prof = profile name (\j -> milliWeight (JT.jetCost j)) (const Nothing) (D.jetDag (t :: D.JetDag (Route s) a b))
        occ = Map.toList (Map.fromListWith (+) [ (drop 9 (niKind n), niMult n) | n <- prof, take 9 (niKind n) == "jet:cand:" ])
    in total `seq` (total, occ)
 where
  name :: Route s x y -> String
  name (Route (ZKnown _)) = "known"
  name (Route (ZCand c)) = "cand:" ++ candName c
