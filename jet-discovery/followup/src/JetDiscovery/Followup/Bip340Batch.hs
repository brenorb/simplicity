{-# LANGUAGE ScopedTypeVariables, RankNTypes, GADTs #-}
-- | BIP 340 batch verification of four signatures with the existing jets.
--
-- BIP 340 "Batch Verification": with a_1 = 1 and a_2..a_u derived from a hash
-- of all inputs, accept iff
--
-- > (s_1 + a_2 s_2 + ... + a_u s_u) G = R_1 + a_2 R_2 + ... + a_u R_u + e_1 P_1 + (a_2 e_2) P_2 + ... + (a_u e_u) P_u
--
-- The existing jet set has no multi-scalar multiplication, so each of the
-- 2u - 1 variable-base products is a separate 'scale' (a_1 R_1 is a mixed
-- addition), and s G is one 'generate'.  The program measures what batching
-- costs today against u separate 'bip_0340_verify' calls.
--
-- The coefficients are a_i = int(SHA-256(SHA-256(all inputs) || i)) mod n for
-- i = 2..u (BIP 340 leaves the CSPRNG to the implementation).  Messages are
-- 32 bytes.  Outside the frozen corpus; compiled with -ifollowup/src.
module JetDiscovery.Followup.Bip340Batch
  ( entry, batchProgram, batchVectors, Item, bipRows
  ) where

import Prelude hiding (drop, take, not, and, or)
import qualified Prelude as P
import qualified Data.ByteString as BS
import qualified Data.List as L
import Simplicity.Term.Core
import Simplicity.Programs.Bit
import Simplicity.Programs.Sha256.Lib
import qualified Simplicity.Programs.LibSecp256k1.Lib as Secp
import Simplicity.Ty.Word hiding (Vector)
import qualified Simplicity.Ty.Word as TyW
import JetDiscovery.Lib.Bytes (konst, failure, w256FromBytes)
import JetDiscovery.Tx
import JetDiscovery.Types
import qualified JetDiscovery.Ref.Bip340 as Ref

-- | (public key, (message, (r, s)))
type Item = (Word256, (Word256, (Word256, Word256)))
type Batch = TyW.Vector4 Item

addItem :: Assert term => term (Ctx8, Item) Ctx8
addItem = (((oh &&& ioh >>> ctx8Add32) &&& iioh >>> ctx8Add32) &&& iiioh >>> ctx8Add32) &&& iiiih >>> ctx8Add32
 where iioh = ih >>> ih >>> oh
       iiioh = ih >>> ih >>> ih >>> oh
       iiiih = ih >>> ih >>> ih >>> ih

-- | Fold every item of the batch into a hash context.
addAll :: Assert term => TyW.Vector Item v -> term (Ctx8, v) Ctx8
addAll TyW.SingleV = addItem
addAll (TyW.DoubleV v) = (oh &&& ioh >>> addAll v) &&& iih >>> addAll v

-- | x-only key or r |-> affine point with even y (fails if not on the curve).
liftX :: Assert term => term Word256 (Word256, Word256)
liftX = Secp.pubkey_unpack &&& unit >>> match failure (oh >>> Secp.decompress &&& unit >>> match failure oh)

-- | (seed, item) for item index i |-> (a_i s_i, a_i R_i + a_i e_i P_i)
itemT :: forall term. Assert term => Int -> term (Word256, Item) (Word256, ((Word256, Word256), Word256))
itemT i = (aT &&& ih) >>> body
 where
  aT :: term (Word256, Item) Word256
  aT | i == 1 = unit >>> konst (toWord256 1)
     | otherwise = ((unit >>> ctx8Init) &&& oh >>> ctx8Add32) &&& (unit >>> konst (toWord64 (toInteger i))) >>> ctx8Add8 >>> ctx8Finalize >>> Secp.scalar_normalize
  -- input (a, (pk, (m, (r, s))))
  sigT = ih >>> ih >>> ih >>> Secp.signature_unpack &&& unit >>> match failure oh   -- (r as FE, s as Scalar)
  e = (((unit >>> ctx8InitTag "BIP0340/challenge") &&& (ih >>> ih >>> ih >>> oh) >>> ctx8Add32) &&& (ih >>> oh) >>> ctx8Add32) &&& (ih >>> ih >>> oh) >>> ctx8Add32
      >>> ctx8Finalize >>> Secp.scalar_normalize
  pPt = ih >>> oh >>> liftX
  rPt = sigT >>> oh >>> liftX
  gej = iden &&& (unit >>> konst (toWord256 1))
  body = ((oh &&& (sigT >>> ih)) >>> Secp.scalar_multiply)
     &&& (if i == 1
            then ((e &&& (pPt >>> gej)) >>> Secp.scale) &&& rPt >>> Secp.gej_ge_add
            else (((oh &&& (rPt >>> gej)) >>> Secp.scale) &&& (((oh &&& e) >>> Secp.scalar_multiply) &&& (pPt >>> gej) >>> Secp.scale)) >>> Secp.gej_add)

-- | (seed, batch) |-> (sum a_i s_i, sum of point terms), items numbered from 1.
foldT :: Assert term => Int -> TyW.Vector Item v -> term (Word256, v) (Word256, ((Word256, Word256), Word256))
foldT i TyW.SingleV = itemT i
foldT i (TyW.DoubleV v) = ((oh &&& ioh >>> foldT i v) &&& (oh &&& iih >>> foldT (i + TyW.vectorSize v) v))
                        >>> ((ooh &&& ioh) >>> Secp.scalar_add) &&& ((oih &&& iih) >>> Secp.gej_add)

batchT :: Assert term => term Batch ()
batchT = (((unit >>> ctx8Init) &&& iden >>> addAll TyW.vector4 >>> ctx8Finalize) &&& iden) >>> foldT 1 TyW.vector4
     >>> ((oh >>> Secp.generate) &&& ih >>> Secp.gej_equiv) &&& unit >>> cond unit failure

-- Corpus entry ----------------------------------------------------------------------

data Row = Row { rIndex :: Int, rPk :: BS.ByteString, rMsg :: BS.ByteString, rSig :: BS.ByteString, rOk :: Bool }

bipRows :: IO [(Int, Bool)]
bipRows = map (\r -> (rIndex r, rOk r)) <$> loadRows

loadRows :: IO [Row]
loadRows = do
  ls <- lines <$> readFile "vendor-specs/bips/bip-0340_test-vectors.csv"
  return [ Row (read i) (unhex pk) (unhex msg) (unhex sig) (res == "TRUE")
         | l <- P.drop 1 ls, let (i:_:pk:_:msg:sig:res:_) = splitOn ',' l, BS.length (unhex msg) == 32 ]
 where
  splitOn c s = case break (== c) s of
    (a, []) -> [a]
    (a, _:r) -> a : splitOn c r

itemOf :: Row -> Item
itemOf r = (w256FromBytes (rPk r), (w256FromBytes (rMsg r), (w256FromBytes (BS.take 32 (rSig r)), w256FromBytes (BS.drop 32 (rSig r)))))

batchProgram :: Batch -> Prog
batchProgram b = Prog (witness b >>> batchT)

batchVectors :: IO [Vector Batch]
batchVectors = do
  rows <- loadRows
  let valid = [ r | r <- rows, rOk r ]
      invalid = [ r | r <- rows, P.not (rOk r) ]
      env = mkEnv (mkTx 2 [mkInput (dummyOutpoint 0) 1000 mempty 0] [mkOutput 900 mempty] 0) 0 defaultTap
      batch [a, b, c, d] = ((itemOf a, itemOf b), (itemOf c, itemOf d))
      batch _ = error "batch of 4"
      name rs = "BIP340 rows " ++ L.intercalate "," (map (show . rIndex) rs)
      accepts = [ rs | k <- [0 .. length valid - 1], let rs = [ v | (j, v) <- zip [0 :: Int ..] valid, j /= k ], length rs == 4 ]
      rejects = [ L.take j base ++ [bad] ++ L.drop (j + 1) base | (bad, j) <- zip invalid (cycle [0 .. 3]) ]
      base = L.take 4 valid
  return ([ Vector (name rs ++ " (all valid)") env (batch rs) Accept | rs <- accepts ] ++
          [ Vector (name rs ++ " (row " ++ show (rIndex bad) ++ " invalid)") env (batch rs) Reject
          | rs <- rejects, let bad = head [ r | r <- rs, P.not (rOk r) ] ])

entry :: IO Entry
entry = do
  vs <- batchVectors
  return Entry
    { entryId = "bip340-batch-verification-4"
    , entryTitle = "BIP 340 batch verification of 4 signatures with the existing jet set"
    , entrySpec = "BIP 340 (vendor-specs/bips/bip-0340.mediawiki), section Batch Verification"
    , entryCategory = CovenantBip
    , entryVectorSource = Upstream "vendor-specs/bips/bip-0340_test-vectors.csv: every 4-subset of the five valid 32-byte-message rows; each of the ten invalid rows in a batch with three valid ones"
    , entryAssumptions =
        [ "u = 4 signatures on 32-byte messages; keys, messages and signatures are witness operands"
        , "a_i = SHA-256(SHA-256(all inputs) || i) mod n for i >= 2 (BIP 340 leaves the CSPRNG to the implementation)"
        , "no multi-scalar-multiplication jet: 7 scale calls, 1 mixed addition and 1 generate" ]
    , entryProgram = batchProgram
    , entryVectors = vs
    }
