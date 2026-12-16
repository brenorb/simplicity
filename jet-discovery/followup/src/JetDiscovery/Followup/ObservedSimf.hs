{-# LANGUAGE GADTs, RankNTypes, ScopedTypeVariables #-}
-- | Load programs compiled by SimplicityHL's @simc@ (Elements target) and
-- measure them with the corpus tooling.
--
-- 1. Decode the program bytes with the in-tree Elements decoder
--    ("Simplicity.Elements.Serialization.BitString") and run type inference.
-- 2. Check the decoded commitment root against the CMR @simc@ reports, and
--    compute the static cost with the Elements jet costs.
-- 3. Port the DAG to Bitcoin node by node:
--
--    * core jets and constant words carry over unchanged;
--    * an Elements transaction jet becomes the Bitcoin jet with the same
--      name and the same type, when one exists ('Shared');
--    * any other Elements jet (assets, confidential amounts, issuance,
--      null data, fee outputs, ...) becomes a witness node of the jet's
--      output type ('StandIn').
--
--    A program with no stand-ins is the same Simplicity program over the
--    Bitcoin jet set. A program with stand-ins is a cost projection of its
--    computation, not a semantically equivalent Bitcoin program: the
--    stand-ins replace transaction facts Bitcoin does not have.
--
-- Nothing here modifies the Elements or Bitcoin libraries; both are used
-- read-only. Compiled with -ifollowup/src (see reports/CORPUS-EXPANSION.md).
module JetDiscovery.Followup.ObservedSimf
  ( Decoded(..), JetUse(..)
  , decodeBase64, decodeProgram, decodeRedeem
  , portProg, portedTerm
  , zeroValue, debugDag
  ) where

import qualified Data.ByteString as BS
import Data.Bits (testBit)
import Data.Foldable (toList)
import qualified Data.Map.Strict as Map
import Data.Sequence (Seq)
import Data.Type.Equality ((:~:)(Refl))
import qualified Data.Vector as V
import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.State (StateT)
import Data.Void (Void)

import Simplicity.Digest (Hash256, get256Bits, ivHash, compress, compressHalf)
import Simplicity.Tags (commitmentTag)
import Simplicity.Serialization (getPositive)
import Simplicity.Term.Core (fail)
import Prelude hiding (fail)
import Data.Void (vacuous)
import Simplicity.MerkleRoot (CommitmentRoot, commitmentRoot)
import Simplicity.Serialization (evalStream)
import Simplicity.Ty (Ty, SomeArrow(..), SomeTy(..), UntypedValue, TyC, reflect, reifyArrow, unreflect, getValueR, untypedValueR, equalTyReflect)
import qualified Simplicity.Elements.Jets as EJ
import qualified Simplicity.Elements.Inference as EI
import qualified Simplicity.Elements.Serialization.BitString as EBits
import qualified Simplicity.Elements.StaticAnalysis.Cost as ECost
import qualified Simplicity.Bitcoin.Jets as BJ
import qualified Simplicity.Bitcoin.Inference as BI
import qualified Simplicity.Bitcoin.Term as BTerm

import JetDiscovery.Types (Prog(..))

-- | How one Elements jet was ported.
data JetUse = Core | Shared | StandIn deriving (Eq, Ord, Show)

data Decoded = Decoded
  { dElementsCmr :: Hash256       -- ^ CMR of the decoded DAG, fail nodes included ('rawCmr')
  , dTypedCmr :: Hash256          -- ^ CMR after 'rewriteFails'; equals 'dElementsCmr' when no stand-in was needed
  , dFailStandIns :: Int
  , dElementsCostMilli :: Integer
  , dNodes :: Int
  , dJets :: Map.Map (String, JetUse) Int  -- ^ jet name and port kind, with node count
  , dBitcoinDag :: BI.SimplicityDag Seq Ty (SomeArrow BJ.JetType) UntypedValue
  }

decodeBase64 :: String -> Either String BS.ByteString
decodeBase64 s0 = BS.pack <$> go (filter (/= '=') s0)
 where
  alphabet = ['A'..'Z'] ++ ['a'..'z'] ++ ['0'..'9'] ++ "+/"
  val c = maybe (Left ("bad base64 character " ++ show c)) Right (lookup c (zip alphabet [0 :: Int ..]))
  go cs = do
    vs <- mapM val cs
    let bits = concatMap (\v -> [testBit v i | i <- [5,4..0]]) vs
        bytes = takeWhile ((== 8) . length) (chunks bits)
    return [ fromIntegral (foldl (\acc b -> 2 * acc + fromEnum b) 0 c) | c <- bytes ]
  chunks [] = []
  chunks xs = take 8 xs : chunks (drop 8 xs)

bitsOf :: BS.ByteString -> [Bool]
bitsOf = concatMap (\w -> [testBit w i | i <- [7,6..0]]) . BS.unpack

abortS :: StateT [Bool] Maybe Void
abortS = lift Nothing

type ElemDag w = EI.SimplicityDag Seq Ty (SomeArrow EJ.JetType) w

-- | 'Simplicity.Serialization.BitString.getDagNoWitnessLengthCode' (copied
-- from Haskell/Indef/Simplicity/Serialization/BitString.hs) plus @fail@ nodes.
--
-- The in-tree decoder aborts on a @fail@ node (code 01010 followed by 512 bits
-- of entropy; @uFail@ is a TODO in "Simplicity.Inference"), and 'EI.TermF'
-- has no fail constructor. SimplicityHL emits one for every @panic!()@.
-- Here a fail node decodes as a 'EI.Hidden' node holding the fail node's CMR,
-- flagged 'True'. 'rewriteFails' then makes the DAG typeable, and 'rawCmr'
-- computes the exact CMR of the original DAG.
-- Disconnect with one child (01011) still aborts, as in the in-tree decoder.
type RawNode = (Bool, EI.TermF () (SomeArrow EJ.JetType) () Integer)

getDagWithFail :: forall m. Monad m => m Void -> m Bool -> m (V.Vector RawNode)
getDagWithFail abort next = do
  len <- getPositive next
  V.replicateM (fromInteger len) node
 where
  (&) :: forall x. m x -> m x -> m x
  l & r = next >>= \b -> if b then r else l
  node = (getBody >>= \(f, b) -> (,) f <$> traverse (\_ -> getPositive next) b)
       & ((,) False . EI.Jet <$> EJ.getJetBit abort next)
  plain x = return (False, x)
  getBody =
   (((plain (EI.uComp () ()) & plain (EI.uCase () ())) & (plain (EI.uPair () ()) & plain (EI.uDisconnect () ()))) &
    ((plain (EI.uInjl ()) & plain (EI.uInjr ())) & (plain (EI.uTake ()) & plain (EI.uDrop ())))) &
   (((plain EI.uIden & plain EI.uUnit) & (failNode & vacuous abort)) &
    (((,) False . EI.uHidden <$> get256Bits next) & plain (EI.uWitness ())))
  failNode = do
    h1 <- get256Bits next
    h2 <- get256Bits next
    return (True, EI.uHidden (commitmentRoot (fail (h1, h2) :: CommitmentRoot () ())))

-- | Commitment root of the raw DAG, fail nodes included, computed node by
-- node with the formulas of "Simplicity.MerkleRoot" (commit = ivHash . tag).
rawCmr :: V.Vector RawNode -> Hash256
rawCmr raw = V.last roots
 where
  roots = V.imap go raw
  at i o = roots V.! (i - fromInteger o)
  tg t = ivHash (commitmentTag t)
  two t a b = ivHash (compress (commitmentTag t) (a, b))
  one t a = ivHash (compressHalf (commitmentTag t) a)
  go i (_, n) = case n of
    EI.Iden _ -> tg "iden"
    EI.Unit _ -> tg "unit"
    EI.Injl _ _ _ x -> one "injl" (at i x)
    EI.Injr _ _ _ x -> one "injr" (at i x)
    EI.Take _ _ _ x -> one "take" (at i x)
    EI.Drop _ _ _ x -> one "drop" (at i x)
    EI.Comp _ _ _ x y -> two "comp" (at i x) (at i y)
    EI.Case _ _ _ _ x y -> two "case" (at i x) (at i y)
    EI.Pair _ _ _ x y -> two "pair" (at i x) (at i y)
    EI.Disconnect _ _ _ _ x _ -> one "disconnect" (at i x)
    EI.Hidden h -> h
    EI.Witness _ _ _ -> tg "witness"
    EI.Jet (SomeArrow j) -> jetCmr j
  jetCmr :: (TyC a, TyC b) => EJ.JetType a b -> Hash256
  jetCmr j = commitmentRoot (EJ.asJet j `asTypeOf` cr j)
  cr :: EJ.JetType a b -> CommitmentRoot a b
  cr _ = undefined

-- | Make the DAG typeable. A fail node used only as a @case@ branch stays a
-- 'EI.Hidden' node: that is exactly @assertl@/@assertr@ (same CMR, same
-- semantics). A fail node with any other parent (for example the second
-- child of @comp@ after a statement-level @panic!()@) becomes an
-- always-failing stand-in of the same (inferred) type:
--
-- > comp (pair (injl unit) iden) (case HIDDEN witness)
--
-- which takes the hidden branch and fails. It changes the CMR (so the CMR
-- check uses 'rawCmr') and adds a few hundred milliWU on that path.
rewriteFails :: V.Vector RawNode -> (Int, V.Vector (EI.TermF () (SomeArrow EJ.JetType) () Integer))
rewriteFails raw = (length standIns, V.fromList (reverse out))
 where
  kids i n = [ (k, i - fromInteger o) | (k, o) <- zip [0 :: Int ..] (toList n) ]
  isFail i = fst (raw V.! i)
  -- fail nodes with a parent other than a case with one non-hidden branch
  standIns = [ c | (i, (_, n)) <- zip [0..] (V.toList raw), (k, c) <- kids i n, isFail c, not (caseOk n k i) ]
  caseOk n k i = case n of
    EI.Case _ _ _ _ x y -> let other = if k == 0 then i - fromInteger y else i - fromInteger x
                           in not (isHiddenNode other) || (k == 1)  -- if both hidden, rewrite the left one
    _ -> False
  isHiddenNode j = case snd (raw V.! j) of EI.Hidden _ -> True; _ -> False
  need = foldr (\c acc -> c : acc) [] standIns
  (out, _, _) = V.ifoldl' step ([], Map.empty, 0 :: Int) raw
  step (acc, idx, next) i (_, n)
    | i `elem` need =
        let h = case n of EI.Hidden x -> x; _ -> error "rewriteFails"
            nodes = [ EI.uUnit, EI.uInjl 1, EI.uIden, EI.uPair 2 1, EI.uHidden h, EI.uWitness (), EI.uCase 2 1, EI.uComp 4 1 ]
        in (reverse nodes ++ acc, Map.insert i (next + 7) idx, next + 8)
    | otherwise =
        let n' = fmap (\_ -> ()) n
            cs = [ idx Map.! c | (_, c) <- kids i n ]
            m = fillKids n' [ toInteger (next - c) | c <- cs ]
        in (m : acc, Map.insert i next idx, next + 1)
  fillKids n' os = snd (mapAccumLList (\(o:rest) _ -> (rest, o)) os n')

mapAccumLList :: Traversable t => (s -> a -> (s, b)) -> s -> t a -> (s, t b)
mapAccumLList f s0 t = let (s, r) = runState' (traverse (\a -> St (\s' -> let (s'', b) = f s' a in (s'', b))) t) s0 in (s, r)

newtype St s a = St { runSt :: s -> (s, a) }
instance Functor (St s) where fmap f (St g) = St (\s -> let (s', a) = g s in (s', f a))
instance Applicative (St s) where
  pure a = St (\s -> (s, a))
  St f <*> St g = St (\s -> let (s1, h) = f s; (s2, a) = g s1 in (s2, h a))
runState' :: St s a -> s -> (s, a)
runState' = runSt

-- | Zero value (every sum takes its left branch) of a type.
zeroValue :: Ty -> UntypedValue
zeroValue ty = case reflect ty of
  SomeTy rb -> case evalStream (\next -> getValueR rb next) (repeat False) of
    Just v -> untypedValueR rb v
    Nothing -> error "zeroValue: impossible"

-- | Decode a commit program (no witness data). Witness nodes get zero
-- values of their inferred types: static cost and CMR do not depend on them.
decodeProgram :: BS.ByteString -> Either String Decoded
decodeProgram bytes = do
  raw <- maybe (Left "program bit stream does not decode") Right $
           evalStream (\next -> getDagWithFail abortS next) (bitsOf bytes)
  let (nStand, dag) = rewriteFails raw
  tyDag <- EI.typeInference (undefined :: proxy () ()) dag
  finish (rawCmr raw) nStand (fmap (\n -> case n of
                        EI.Witness a b () -> EI.Witness a b (zeroValue b)
                        EI.Iden a -> EI.Iden a
                        EI.Unit a -> EI.Unit a
                        EI.Injl a b c x -> EI.Injl a b c x
                        EI.Injr a b c x -> EI.Injr a b c x
                        EI.Take a b c x -> EI.Take a b c x
                        EI.Drop a b c x -> EI.Drop a b c x
                        EI.Comp a b c x y -> EI.Comp a b c x y
                        EI.Case a b c d x y -> EI.Case a b c d x y
                        EI.Pair a b c x y -> EI.Pair a b c x y
                        EI.Disconnect a b c d x y -> EI.Disconnect a b c d x y
                        EI.Hidden h -> EI.Hidden h
                        EI.Jet j -> EI.Jet j) tyDag)

-- | Decode a redeem program (program bytes plus separate witness bytes, as
-- produced by @simc --wit@).
decodeRedeem :: BS.ByteString -> BS.ByteString -> Either String Decoded
decodeRedeem prog wit = do
  raw <- maybe (Left "program bit stream does not decode") Right $
           evalStream (\next -> getDagWithFail abortS next) (bitsOf prog)
  let (nStand, dag) = rewriteFails raw
  tyDag <- EI.typeInference (undefined :: proxy () ()) dag
  wDag <- maybe (Left "witness bit stream does not decode") Right $
            evalStream (\next -> EBits.getWitnessData tyDag next) (bitsOf wit ++ repeat False)
  finish (rawCmr raw) nStand wDag

finish :: Hash256 -> Int -> ElemDag UntypedValue -> Either String Decoded
finish raw nStand wDag = do
  cmr <- commitmentRoot <$> (EI.typeCheck wDag :: Either String (CommitmentRoot () ()))
  cost <- ECost.milliWeigh <$> (EI.typeCheck wDag :: Either String (ECost.TermWeight () ()))
  let ported = fmap portNode wDag
      uses = Map.fromListWith (+) [ (k, 1) | (_, Just k) <- toList ported ]
  return Decoded
    { dElementsCmr = raw
    , dTypedCmr = cmr
    , dFailStandIns = nStand
    , dElementsCostMilli = cost
    , dNodes = length wDag
    , dJets = uses
    , dBitcoinDag = fmap fst ported
    }

-- Bitcoin jets by display name (constant words are handled separately).
bitcoinByName :: Map.Map String (SomeArrow BJ.JetType)
bitcoinByName = Map.fromList [ (nameB j, sj) | sj@(SomeArrow j) <- Map.elems BJ.jetMap ]

nameB :: BJ.JetType a b -> String
nameB = lastWord . show

nameE :: EJ.JetType a b -> String
nameE = lastWord . show

lastWord :: String -> String
lastWord = last . words . filter (`notElem` "()")

portNode :: EI.TermF Ty (SomeArrow EJ.JetType) UntypedValue Integer
         -> (BI.TermF Ty (SomeArrow BJ.JetType) UntypedValue Integer, Maybe (String, JetUse))
portNode n = case n of
  EI.Iden a -> (BI.Iden a, Nothing)
  EI.Unit a -> (BI.Unit a, Nothing)
  EI.Injl a b c x -> (BI.Injl a b c x, Nothing)
  EI.Injr a b c x -> (BI.Injr a b c x, Nothing)
  EI.Take a b c x -> (BI.Take a b c x, Nothing)
  EI.Drop a b c x -> (BI.Drop a b c x, Nothing)
  EI.Comp a b c x y -> (BI.Comp a b c x y, Nothing)
  EI.Case a b c d x y -> (BI.Case a b c d x y, Nothing)
  EI.Pair a b c x y -> (BI.Pair a b c x y, Nothing)
  EI.Disconnect a b c d x y -> (BI.Disconnect a b c d x y, Nothing)
  EI.Hidden h -> (BI.Hidden h, Nothing)
  EI.Witness a b w -> (BI.Witness a b w, Nothing)
  EI.Jet (SomeArrow j) -> portJet j

portJet :: forall a b. (TyC a, TyC b) => EJ.JetType a b
        -> (BI.TermF Ty (SomeArrow BJ.JetType) UntypedValue Integer, Maybe (String, JetUse))
portJet j = case j of
  EJ.ConstWordJet cw -> (BI.Jet (SomeArrow (BJ.ConstWordJet cw)), Just ("ConstWord", Core))
  EJ.CoreJet c -> (BI.Jet (SomeArrow (BJ.CoreJet c)), Just (nameE j, Core))
  EJ.ElementsJet _ -> case Map.lookup (nameE j) bitcoinByName of
    Just (SomeArrow bj) | Just bj' <- sameType bj -> (BI.Jet (SomeArrow bj'), Just (nameE j, Shared))
    _ -> (BI.Witness (unreflect ra) (unreflect rb) (zeroValue (unreflect rb)), Just (nameE j, StandIn))
 where
  (ra, rb) = reifyArrow j
  sameType :: forall c d. (TyC c, TyC d) => BJ.JetType c d -> Maybe (BJ.JetType a b)
  sameType bj = case reifyArrow bj of
    (rc, rd) -> case (equalTyReflect rc ra, equalTyReflect rd rb) of
      (Just Refl, Just Refl) -> Just bj
      _ -> Nothing

-- | The ported program as a polymorphic Bitcoin term.
portedTerm :: BI.SimplicityDag Seq Ty (SomeArrow BJ.JetType) UntypedValue
           -> (forall term. (BTerm.Simplicity term, BTerm.Primitive term) => term () ())
portedTerm dag = either (error . ("ported program type check: " ++)) id (BI.typeCheck dag)

portProg :: Decoded -> Prog
portProg d = Prog (portedTerm (dBitcoinDag d))

-- | The raw decoded DAG (diagnostics only).
debugDag :: BS.ByteString -> Maybe (V.Vector RawNode)
debugDag bytes = evalStream (\next -> getDagWithFail abortS next) (bitsOf bytes)
