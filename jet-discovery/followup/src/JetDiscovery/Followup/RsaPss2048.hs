{-# OPTIONS_GHC -O0 #-}
{-# LANGUAGE ScopedTypeVariables, RankNTypes, GADTs #-}
-- | Full RSASSA-PSS-VERIFY (RFC 8017 sections 8.1.2 and 9.1.2) for one
-- 2048-bit public key, SHA-256, MGF1-SHA-256, 32-byte salt.
--
-- The modulus N and e = 65537 are policy constants (the Wycheproof key).
-- s^e mod N is computed as 16 squarings and one multiplication by s.  Each
-- modular multiplication takes its quotient from the witness:
--
-- > a * b = q * N + r,   0 <= r < N
--
-- checked as: a*b - q*N does not borrow, its high 2048 bits are zero, and the
-- low half r is below N.  That r is the unique residue, so a dishonest hint can
-- only make the program fail, never change the result.  The 17 hints cost
-- 17 * 2048 witness bits.
--
-- EMSA-PSS-VERIFY is checked by building the one encoded message EM that
-- the witness salt allows and comparing it with s^e mod N:
--
-- > H  = SHA-256(0x00 * 8 || SHA-256(M) || salt)
-- > DB = 0x00 * 190 || 0x01 || salt
-- > EM = ((DB xor MGF1(H, 223)) with its top bit cleared) || H || 0xbc
--
-- This is equivalent to the RFC's step-by-step check (top bit of maskedDB zero,
-- trailer 0xbc, zero padding, the 0x01 separator, H = H'), and the salt is fixed by EM, so
-- there is one accepting witness per valid signature.
--
-- Bounds: messages of 0 to 63 bytes (the vectors have 0 to 32); the signature
-- is exactly 256 bytes.  RFC 8017 rejects other lengths before any arithmetic,
-- and here the witness type does the same.
module JetDiscovery.Followup.RsaPss2048
  ( entry, wycheproofFile, PssW, rsaPssT, modmulHintT
  , Key(..), Case(..), loadWycheproof, refVerify, refEncodedMessage, hintsFor
  ) where

import Prelude hiding (drop, take, not, and, or)
import qualified Prelude as P
import qualified Data.ByteString as BS
import qualified Data.ByteString.Char8 as BSC
import qualified Data.Bits as Bits
import Data.Char (isSpace)
import Simplicity.Term.Core
import Simplicity.Programs.Bit
import qualified Simplicity.Programs.Arith as Arith
import qualified Simplicity.Programs.Word as W
import Simplicity.Programs.Generic (eq)
import Simplicity.Programs.Sha256.Lib
import Simplicity.Ty.Word hiding (Vector)
import qualified Simplicity.Ty.Word as TyW
import JetDiscovery.Lib.Bytes (konst, failure, w8, w32, w256FromBytes, buffer63FromBytes)
import JetDiscovery.Tx
import JetDiscovery.Types

wycheproofFile :: FilePath
wycheproofFile = "vendor-specs-followup/rsa/rsa_pss_2048_sha256_mgf1_32_test.json"

-- Reference (Integer / ByteString) --------------------------------------------

data Key = Key { kN :: Integer, kE :: Integer }

data Case = Case { cId :: Int, cComment :: String, cMsg :: BS.ByteString, cSig :: BS.ByteString, cValid :: Bool }

h :: BS.ByteString -> BS.ByteString
h = hashToBytes . sha256

i2osp :: Int -> Integer -> BS.ByteString
i2osp len x = BS.pack [ fromIntegral ((x `div` (256 ^ k)) `mod` 256) | k <- reverse [0 .. len - 1] ]

os2ip :: BS.ByteString -> Integer
os2ip = BS.foldl' (\a b -> a * 256 + fromIntegral b) 0

-- | RSAVP1: s^e mod N, or Nothing if the signature is not k bytes or not below N.
refEncodedMessage :: Key -> BS.ByteString -> Maybe BS.ByteString
refEncodedMessage k sig
  | BS.length sig /= 256 = Nothing
  | s >= kN k = Nothing
  | otherwise = Just (i2osp 256 (powMod s (kE k) (kN k)))
 where s = os2ip sig

powMod :: Integer -> Integer -> Integer -> Integer
powMod _ 0 _ = 1
powMod b e m | even e = let x = powMod b (e `div` 2) m in x * x `mod` m
             | otherwise = b * powMod b (e - 1) m `mod` m

mgf1 :: BS.ByteString -> Int -> BS.ByteString
mgf1 seed len = BS.take len (BS.concat [ h (seed <> i2osp 4 c) | c <- [0 .. fromIntegral ((len + 31) `div` 32) - 1] ])

-- | RFC 8017 EMSA-PSS-VERIFY with emBits = 2047, hLen = sLen = 32, step by step.
refVerify :: Key -> Case -> Bool
refVerify k c = case refEncodedMessage k (cSig c) of
  Nothing -> False
  Just em ->
    let maskedDB = BS.take 223 em
        hh = BS.take 32 (BS.drop 223 em)
        db0 = BS.pack (BS.zipWith Bits.xor maskedDB (mgf1 hh 223))
        db = BS.cons (BS.head db0 Bits..&. 0x7f) (BS.tail db0)
        salt = BS.drop 191 db
        m' = BS.replicate 8 0 <> h (cMsg c) <> salt
    in BS.last em == 0xbc
       && BS.head maskedDB < 0x80
       && BS.all (== 0) (BS.take 190 db) && BS.index db 190 == 1
       && h m' == hh

-- | The salt a valid EM carries (bytes 191..222 of DB); for an invalid EM it is
-- whatever those bytes unmask to, which the program then rejects.
refSalt :: BS.ByteString -> BS.ByteString
refSalt em = BS.pack (BS.zipWith Bits.xor (BS.drop 191 (BS.take 223 em)) (BS.drop 191 (mgf1 (BS.take 32 (BS.drop 223 em)) 223)))

-- | Quotient hints for x -> x^2 (16 times) then x -> x*s.
hintsFor :: Key -> Integer -> [Integer]
hintsFor k s = go (16 :: Int) s
 where
  n = kN k
  go 0 x = [x * s `div` n]
  go i x = (x * x `div` n) : go (i - 1) (x * x `mod` n)

-- Minimal JSON reader for the Wycheproof file (strings, numbers, arrays, objects).
data J = JS String | JN Integer | JA [J] | JO [(String, J)] | JB Bool | JNull

parseJ :: String -> J
parseJ s0 = case val (dropWhile isSpace s0) of (v, _) -> v
 where
  ws = dropWhile isSpace
  val ('"':r) = let (str, r') = strLit r in (JS str, ws r')
  val ('[':r) = arr (ws r) []
  val ('{':r) = obj (ws r) []
  val ('t':'r':'u':'e':r) = (JB True, ws r)
  val ('f':'a':'l':'s':'e':r) = (JB False, ws r)
  val ('n':'u':'l':'l':r) = (JNull, ws r)
  val r = let (d, r') = span (`elem` "-0123456789") r in (JN (read d), ws r')
  strLit ('\\':c:r) = let (a, b) = strLit r in (c : a, b)
  strLit ('"':r) = ([], r)
  strLit (c:r) = let (a, b) = strLit r in (c : a, b)
  strLit [] = error "unterminated string"
  arr (']':r) acc = (JA (reverse acc), ws r)
  arr r acc = let (v, r') = val r in case r' of
    ',':r'' -> arr (ws r'') (v : acc)
    ']':r'' -> (JA (reverse (v : acc)), ws r'')
    _ -> error "bad array"
  obj ('}':r) acc = (JO (reverse acc), ws r)
  obj ('"':r) acc = let (k, r1) = strLit r in case ws r1 of
    ':':r2 -> let (v, r3) = val (ws r2) in case r3 of
      ',':r4 -> obj (ws r4) ((k, v) : acc)
      '}':r4 -> (JO (reverse ((k, v) : acc)), ws r4)
      _ -> error "bad object"
    _ -> error "bad key"
  obj _ _ = error "bad object"

field :: String -> J -> J
field k (JO kv) = maybe (error ("missing " ++ k)) id (lookup k kv)
field k _ = error ("not an object at " ++ k)

str :: J -> String
str (JS s) = s
str _ = error "not a string"

unhexBS :: String -> BS.ByteString
unhexBS = BS.pack . go
 where go (a:b:r) = fromIntegral (read ['0','x',a,b] :: Int) : go r
       go _ = []

loadWycheproof :: IO (Key, [Case])
loadWycheproof = do
  j <- parseJ <$> readFile wycheproofFile
  let JA [g] = field "testGroups" j
      n = os2ip (unhexBS (str (field "n" g)))
      e = os2ip (unhexBS (str (field "e" g)))
      JA ts = field "tests" g
      mk t = Case (let JN i = field "tcId" t in fromInteger i) (str (field "comment" t))
                  (unhexBS (str (field "msg" t))) (unhexBS (str (field "sig" t))) (str (field "result" t) == "valid")
  return (Key n e, map mk ts)

-- Simplicity program -----------------------------------------------------------

-- | ((message, signature), (salt, (16 squaring hints, final multiplication hint)))
type PssW = ((Buffer63 Word8, Word2048), (Word256, (Vector16 Word2048, Word2048)))

-- | ((a, b), q) |-> a*b mod N, given q = floor(a*b / N).
modmulHintT :: forall term. Assert term => Integer -> term ((Word2048, Word2048), Word2048) Word2048
modmulHintT n = (oh >>> Arith.multiply word2048) &&& ((ih &&& nT) >>> Arith.multiply word2048)
            >>> Arith.subtract word4096
            >>> cond failure iden                                    -- a*b >= q*N
            >>> (oh >>> Arith.is_zero word2048) &&& ih >>> cond iden failure  -- high half zero
            >>> (iden &&& nT >>> Arith.lt word2048) &&& iden >>> cond iden failure  -- r < N
 where
  nT :: forall a. TyC a => term a Word2048
  nT = unit >>> konst (toWord2048 n)

-- | (x, hints) |-> x^(2^16) mod N.
squarings :: forall term v. (Assert term, TyC v) => Integer -> TyW.Vector Word2048 v -> term (Word2048, v) Word2048
squarings n SingleV = (oh &&& oh) &&& ih >>> modmulHintT n
squarings n (DoubleV v) = (oh &&& ioh >>> squarings n v) &&& iih >>> squarings n v

-- | (s, (hints, last hint)) |-> s^65537 mod N, after checking s < N.
rsavp1T :: Assert term => Integer -> term (Word2048, (Vector16 Word2048, Word2048)) Word2048
rsavp1T n = (oh &&& (unit >>> konst (toWord2048 n)) >>> Arith.lt word2048) &&& iden >>> cond iden failure
        >>> ((oh &&& ioh >>> squarings n vector16) &&& oh) &&& iih >>> modmulHintT n

-- | Replace the last byte of a 256-bit word.
setLow :: forall term v. (Core term, TyC v) => TyW.Vector Word8 v -> term (v, Word8) v
setLow SingleV = ih
setLow (DoubleV v) = ooh &&& (oih &&& ih >>> setLow v)

-- | (message, salt) |-> the only EM that EMSA-PSS-VERIFY accepts with this salt.
expectedEmT :: Assert term => term (Buffer63 Word8, Word256) Word2048
expectedEmT = iden &&& hT >>> body
 where
  sha = (unit >>> ctx8Init) &&& iden
  mHash = (unit >>> ctx8Init) &&& oh >>> ctx8AddBuffer buffer63 >>> ctx8Finalize
  -- H = SHA-256(0x00 * 8 || mHash || salt)
  hT = (((unit >>> ctx8Init) &&& (unit >>> Arith.zero word64) >>> ctx8Add8) &&& mHash >>> ctx8Add32) &&& ih >>> ctx8Add32 >>> ctx8Finalize
  -- input ((msg, salt), H)
  mask c = (ih >>> sha >>> ctx8Add32) &&& (unit >>> konst (w32 c)) >>> ctx8Add4 >>> ctx8Finalize
  -- (H[0], H << 8 | 0xbc)
  tailT = ih &&& (unit >>> konst (w8 0xbc)) >>> W.full_shift word256 word8
  topClear = unit >>> konst (toWord256 (2 ^ (255 :: Int) - 1))
  e0 = (mask 0 &&& topClear) >>> W.bitwise_and word256
  -- (salt[0], salt << 8)
  saltSplit = oih &&& (unit >>> konst (w8 0)) >>> W.full_shift word256 word8
  -- DB bytes 160..191 = 0x00 * 30 || 0x01 || salt[0]
  d5 = (unit >>> konst (toWord256 1)) &&& (saltSplit >>> oh) >>> W.full_shift word256 word8 >>> ih
  e5 = mask 5 &&& d5 >>> W.bitwise_xor word256
  e6 = ((mask 6 &&& (saltSplit >>> ih) >>> W.bitwise_xor word256) &&& (tailT >>> oh)) >>> setLow vector32
  body = ((e0 &&& mask 1) &&& (mask 2 &&& mask 3)) &&& ((mask 4 &&& e5) &&& (e6 &&& (tailT >>> ih)))

-- | The full verifier over witness 'PssW'.
rsaPssT :: Assert term => Integer -> term PssW ()
rsaPssT n = ((oih &&& iih >>> rsavp1T n) &&& (ooh &&& ioh >>> expectedEmT) >>> eq) &&& unit >>> cond unit failure

-- Corpus entry --------------------------------------------------------------------

witnessFor :: Key -> Case -> PssW
witnessFor k c = ((buffer63FromBytes (cMsg c), toWord2048 s), (w256FromBytes salt, (v16 (P.take 16 hs), toWord2048 (last hs))))
 where
  s = os2ip (cSig c)
  hs = hintsFor k s
  em = i2osp 256 (powMod s (kE k) (kN k))
  salt = refSalt em
  v16 xs = case map toWord2048 xs of
    [a,b,c',d,e,f,g,h',i,j,k',l,m,n',o,p] -> (((((a,b),(c',d)),((e,f),(g,h'))),(((i,j),(k',l)),((m,n'),(o,p)))))
    _ -> error "16 hints"

entry :: IO (Entry, [Case])
entry = do
  (k, cs) <- loadWycheproof
  let runnable = [ c | c <- cs, BS.length (cSig c) == 256, BS.length (cMsg c) <= 63 ]
      env = mkEnv (mkTx 2 [mkInput (dummyOutpoint 0) 1000 mempty 0] [mkOutput 900 mempty] 0) 0 defaultTap
      vec c = Vector ("Wycheproof tcId " ++ show (cId c) ++ (if null (cComment c) then "" else " (" ++ cComment c ++ ")"))
                     env (witnessFor k c) (if cValid c then Accept else Reject)
  return
    ( Entry
      { entryId = "rsa-pss-2048-full"
      , entryTitle = "RSASSA-PSS-VERIFY, 2048-bit modulus, SHA-256, MGF1-SHA-256, 32-byte salt"
      , entrySpec = "RFC 8017 sections 8.1.2 (RSASSA-PSS-VERIFY) and 9.1.2 (EMSA-PSS-VERIFY)"
      , entryCategory = CrossChain
      , entryVectorSource = Upstream (wycheproofFile ++ " (Wycheproof, every 256-byte signature)")
      , entryAssumptions =
          [ "one fixed public key (N, e = 65537) as policy constants"
          , "17 witness quotient hints, one per modular multiplication; each is checked, and the residue is unique"
          , "messages of 0 to 63 bytes; signatures of exactly 256 bytes (other lengths are rejected before arithmetic, as RFC 8017 8.1.2 step 1 does)"
          , "salt length 32; the salt is a witness operand and is fixed by EM" ]
      , entryProgram = \w -> Prog (witness w >>> rsaPssT (kN k))
      , entryVectors = map vec runnable
      }
    , cs )
