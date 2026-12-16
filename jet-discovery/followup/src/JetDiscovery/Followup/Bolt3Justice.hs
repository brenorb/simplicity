{-# LANGUAGE ScopedTypeVariables, RankNTypes, GADTs #-}
-- | BOLT 3 justice-key client: from a shachain seed and a commitment index,
-- derive the per-commitment secret, the per-commitment point and the
-- revocation public key, and check it against the policy's expected key.
--
-- > secret = generate_from_seed(seed, I)        (BOLT 3 "Per-commitment Secret Requirements")
-- > PCP    = secret * G
-- > revocationpubkey = RB * SHA256(RB || PCP) + PCP * SHA256(PCP || RB)
--
-- This is what a penalty (justice) spend must reproduce after a revoked
-- commitment is broadcast, and it goes beyond the corpus's
-- @app-lightning-to-local@ leaf, which only checks a signature by an already
-- derived revocationpubkey.  PCP * h2 is computed as (secret * h2) * G, so the
-- whole key is one 'linear_combination_1': h1 * RB + (secret * h2) * G.
--
-- Bounds: I < 2^48 (BOLT 3's index range); the revocation basepoint RB and the
-- expected revocationpubkey are policy constants.  Outside the frozen corpus;
-- compiled with -ifollowup/src.
module JetDiscovery.Followup.Bolt3Justice
  ( entry, justiceProgram, justiceVectors, appendixD, appendixE, refGenerateFromSeed, refRevocationPubkey, compress, decompressRef
  ) where

import Prelude hiding (drop, take, not, and, or)
import qualified Prelude as P
import qualified Data.ByteString as BS
import qualified Data.Bits as Bits
import Simplicity.Term.Core
import Simplicity.Programs.Bit
import qualified Simplicity.Programs.Arith as Arith
import qualified Simplicity.Programs.Word as W
import Simplicity.Programs.Sha256.Lib
import qualified Simplicity.Programs.LibSecp256k1.Lib as Secp
import Simplicity.Ty.Word hiding (Vector)
import qualified Simplicity.Ty.Word as TyW
import JetDiscovery.Lib.Bytes (konst, failure, w8, w256FromBytes)
import JetDiscovery.Tx
import JetDiscovery.Types
import qualified JetDiscovery.Ref.Bip340 as Ref

-- Reference ------------------------------------------------------------------------

h :: BS.ByteString -> BS.ByteString
h = hashToBytes . sha256

-- | BOLT 3: for B from 47 down to 0, if bit B of I is set, flip bit (B mod 8)
-- of byte (B div 8) and hash.
refGenerateFromSeed :: BS.ByteString -> Integer -> BS.ByteString
refGenerateFromSeed seed i = foldl step seed [47, 46 .. 0]
 where
  step p b | Bits.testBit i b = h (flipBit p b)
           | otherwise = p
  flipBit p b = let (x, y) = BS.splitAt (b `div` 8) p
                in x <> BS.cons (BS.head y `Bits.xor` Bits.bit (b `mod` 8)) (BS.tail y)

compress :: (Integer, Integer) -> BS.ByteString
compress (x, y) = BS.cons (if even y then 2 else 3) (Ref.bytesFromInt x)

decompressRef :: BS.ByteString -> (Integer, Integer)
decompressRef bs = case Ref.liftX (Ref.intFromBytes (BS.drop 1 bs)) of
  Just (x, y) -> if (BS.head bs == 3) == odd y then (x, y) else (x, Ref.p - y)
  Nothing -> error "not on curve"

-- | revocationpubkey from the revocation basepoint and the per-commitment secret.
refRevocationPubkey :: (Integer, Integer) -> Integer -> BS.ByteString
refRevocationPubkey rb secret = compress r
 where
  Just pcp = Ref.pointMul Ref.gPt secret
  h1 = Ref.intFromBytes (h (compress rb <> compress pcp)) `mod` Ref.n
  h2 = Ref.intFromBytes (h (compress pcp <> compress rb)) `mod` Ref.n
  Just r = Ref.pointAdd (Ref.pointMul (Just rb) h1) (Ref.pointMul (Just pcp) h2)

unhex0x :: String -> BS.ByteString
unhex0x = BS.pack . go . P.drop 2
 where go (a:b:r) = fromIntegral (read ['0','x',a,b] :: Int) : go r
       go _ = []

-- | BOLT 3 Appendix D, "Generation Tests": (name, seed, I, output).
appendixD :: [(String, BS.ByteString, Integer, BS.ByteString)]
appendixD =
  [ ("generate_from_seed 0 final node", unhex0x ("0x" ++ replicate 64 '0'), 281474976710655, unhex0x "0x02a40c85b6f28da08dfdbe0926c53fab2de6d28c10301f8f7c4073d5e42e3148")
  , ("generate_from_seed FF final node", unhex0x ("0x" ++ replicate 64 'F'), 281474976710655, unhex0x "0x7cc854b54e3e0dcdb010d7a3fee464a9687be6e8db3be6854c475621e007a5dc")
  , ("generate_from_seed FF alternate bits 1", unhex0x ("0x" ++ replicate 64 'F'), 0xaaaaaaaaaaa, unhex0x "0x56f4008fb007ca9acf0e15b054d5c9fd12ee06cea347914ddbaed70d1c13a528")
  , ("generate_from_seed FF alternate bits 2", unhex0x ("0x" ++ replicate 64 'F'), 0x555555555555, unhex0x "0x9015daaeb06dba4ccc05b91b2f73bd54405f2be9f217fbacd3c5ac2e62327d31")
  , ("generate_from_seed 01 last nontrivial node", unhex0x ("0x" ++ concat (replicate 32 "01")), 1, unhex0x "0x915c75942a26bb3a433a8ce2cb0427c29ec6c1775cfc78328b57f6ba7bfeaa9c")
  ]

-- | BOLT 3 Appendix E: (revocation basepoint, per_commitment_secret, revocationpubkey).
appendixE :: (BS.ByteString, Integer, BS.ByteString)
appendixE = ( unhex0x "0x036d6caac248af96f6afa7f904f550253a0f3ef3f5aa2fe6838a95b216691468e2"
            , Ref.intFromBytes (unhex0x "0x1f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100")
            , unhex0x "0x02916e326636d19c33f13e8c0c3a03dd157f332f3e99c317c141dd865eb01f8ff0" )

-- Simplicity ------------------------------------------------------------------------

sha32 :: Assert term => term Word256 Word256
sha32 = (unit >>> ctx8Init) &&& iden >>> ctx8Add32 >>> ctx8Finalize

-- | Bit at position p counted from the most significant bit.
bitAt :: forall term v. (Core term, TyC v) => TyW.Vector Bit v -> Int -> term v Bit
bitAt TyW.SingleV _ = iden
bitAt (TyW.DoubleV v) p | p < TyW.vectorSize v = take (bitAt v p)
                        | otherwise = drop (bitAt v (p - TyW.vectorSize v))

-- | (seed, I) |-> generate_from_seed(seed, I), for I < 2^48.
shachainT :: Assert term => term (Word256, Word64) Word256
shachainT = ((ih &&& konst (toWord64 (2 ^ (48 :: Int))) >>> Arith.lt word64) &&& unit >>> cond unit failure) &&& iden >>> ih
        >>> foldr1 (>>>) [ step b | b <- [47, 46 .. 0] ] >>> oh
 where
  step :: Assert term => Int -> term (Word256, Word64) (Word256, Word64)
  step b = (ih >>> bitAt word64 (63 - b)) &&& iden
       >>> cond (((oh &&& konst (toWord256 (2 ^ (255 - (8 * (b `div` 8) + 7 - b `mod` 8))))) >>> W.bitwise_xor word256 >>> sha32) &&& ih) iden

-- | Hash state after adding a compressed point (parity, x).
addPoint :: Assert term => term (Ctx8, (Bit, Word256)) Ctx8
addPoint = (oh &&& (ioh &&& unit >>> cond (konst (w8 3)) (konst (w8 2))) >>> ctx8Add1) &&& iih >>> ctx8Add32

-- | (seed, I) |-> () iff the derived revocationpubkey is the policy's.
justiceT :: Assert term => (Integer, Integer) -> BS.ByteString -> term (Word256, Word64) ()
justiceT (rbx, rby) expected = shachainT >>> Secp.scalar_normalize >>> (iden &&& pcp) >>> body
 where
  rbPoint :: (Core term, TyC a) => term a (Bit, Word256)
  rbPoint = konst (if odd rby then Right () else Left (), toWord256 rbx)
  rbGej = konst ((toWord256 rbx, toWord256 rby), toWord256 1)
  -- secret |-> PCP as (parity, x)
  pcp = Secp.generate >>> Secp.gej_normalize &&& unit >>> match failure ((oih >>> Secp.fe_is_odd) &&& ooh)
  hashPair :: Assert term => term ((Bit, Word256), (Bit, Word256)) Word256
  hashPair = (((unit >>> ctx8Init) &&& oh >>> addPoint) &&& ih >>> addPoint) >>> ctx8Finalize >>> Secp.scalar_normalize
  h1 = (rbPoint &&& ih) >>> hashPair
  h2 = (ih &&& rbPoint) >>> hashPair
  -- input (secret, pcp)
  body = ((h1 &&& rbGej) &&& ((oh &&& h2) >>> Secp.scalar_multiply)) >>> Secp.linear_combination_1
     >>> (konst (toWord256 (Ref.intFromBytes (BS.drop 1 expected))) &&& iden >>> Secp.gej_x_equiv) &&& (Secp.gej_y_is_odd >>> parityOk)
     >>> cond (iden &&& unit >>> cond unit failure) failure
  parityOk :: Core term => term Bit Bit
  parityOk = if BS.head expected == 3 then iden else not iden

-- Corpus entry ----------------------------------------------------------------------

entry :: Entry
entry = Entry
  { entryId = "app-bolt3-shachain-justice-client"
  , entryTitle = "BOLT 3 justice key derivation: shachain secret, per-commitment point and revocationpubkey"
  , entrySpec = "BOLT 3 (vendor-specs-followup/lightning/03-transactions.md): Per-commitment Secret Requirements and revocationpubkey Derivation; Appendix D and E test vectors"
  , entryCategory = BitcoinApp
  , entryVectorSource = Upstream "vendor-specs-followup/lightning/03-transactions.md Appendix D (all 5 generation tests, outputs checked by the reference) and Appendix E (revocationpubkey derivation, checked by the reference)"
  , entryAssumptions =
      [ "the revocation basepoint (BOLT 3 Appendix E's) and the expected revocationpubkey are policy constants"
      , "the shachain seed and index I < 2^48 are witness operands; the derived secret is reduced mod n (a secret at or above n has probability ~2^-128)"
      , "derivation only: the justice spend's signature check by revocationpubkey is the corpus's app-lightning-to-local leaf" ]
  , entryProgram = justiceProgram
  , entryVectors = justiceVectors
  }

type JW = ((Integer, Integer), BS.ByteString, (BS.ByteString, Integer))

justiceProgram :: JW -> Prog
justiceProgram (rbPt, expected, (seed, i)) = Prog (witness (w256FromBytes seed, toWord64 i) >>> justiceT rbPt expected)

justiceVectors :: [Vector JW]
justiceVectors = vectors
 where
  env = mkEnv (mkTx 2 [mkInput (dummyOutpoint 0) 1000 mempty 0] [mkOutput 900 mempty] 0) 0 defaultTap
  (rbBytes, _, _) = appendixE
  rb = decompressRef rbBytes
  expectFor seed i = refRevocationPubkey rb (Ref.intFromBytes (refGenerateFromSeed seed i))
  vectors =
    [ Vector ("BOLT 3 Appendix D " ++ name ++ ", revocationpubkey with the Appendix E basepoint") env (rb, expectFor seed i, (seed, i)) Accept
    | (name, seed, i, _) <- appendixD ] ++
    [ Vector "wrong index (I - 1) for the expected key" env (rb, expectFor s0 i0, (s0, i0 - 1)) Reject
    , Vector "wrong seed for the expected key" env (rb, expectFor s0 i0, (BS.map (Bits.xor 1) s0, i0)) Reject
    , Vector "index 2^48 (out of BOLT 3's range)" env (rb, expectFor s0 i0, (s0, 2 ^ (48 :: Int))) Reject
    , Vector "expected key with the other parity" env (rb, BS.cons (5 - BS.head (expectFor s0 i0)) (BS.drop 1 (expectFor s0 i0)), (s0, i0)) Reject
    ]
  (_, s0, i0, _) = appendixD !! 2
