-- | Check and measure followup/src/JetDiscovery/Followup/GfKernels.hs.
--
--   ghc -O1 -package-db dist-newstyle/packagedb/ghc-9.8.4 -package jet-discovery \
--       -ifollowup/src tools/GfKernelsSmoke.hs
--
-- 1. FIPS 197 section 4.2's worked products {57}*{83} = {c1} and {57}*{13} = {fe}.
-- 2. Every one of the 65,536 GF(2^8) and 256 GF(2^4) products against the
--    Integer reference (evaluated with the (->) semantics of the same term).
-- 3. Static cost of one product and one multiply-accumulate, as the cost of
--    @witness >>> kernel >>> unit@ minus the cost of @witness >>> unit@.
{-# LANGUAGE RankNTypes #-}
module Main where
import Control.Monad (unless)
import System.Exit (exitFailure)
import System.IO (hFlush, stdout)
import Simplicity.Term.Core hiding (sum)
import Simplicity.Ty.Word
import qualified Simplicity.Programs.Arith as Arith
import qualified Simplicity.Programs.Word as W
import JetDiscovery.Types
import JetDiscovery.Run
import JetDiscovery.Followup.GfKernels

main :: IO ()
main = do
  let m8 a b = fromWord8 (gf256MulT (toWord8 a, toWord8 b))
      m4 a b = fromWord4 (gf16MulT (toWord4 a, toWord4 b))
      fips = [ (0x57, 0x83, 0xc1), (0x57, 0x13, 0xfe) ]
      fipsOk = and [ m8 a b == c && refGf256Mul a b == c | (a, b, c) <- fips ]
      all8 = and [ m8 a b == refGf256Mul a b | a <- [0 .. 255], b <- [0 .. 255] ]
      all4 = and [ m4 a b == refGf16Mul a b | a <- [0 .. 15], b <- [0 .. 15] ]
      t8 a b = fromWord8 (gf256MulTableT (toWord8 a, toWord8 b))
      t4 a b = fromWord4 (gf16MulTableT (toWord4 a, toWord4 b))
      tab8 = and [ t8 a b == refGf256Mul a b | a <- [0 .. 255], b <- [0 .. 255] ]
      tab4 = and [ t4 a b == refGf16Mul a b | a <- [0 .. 15], b <- [0 .. 15] ]
      acc8 = and [ fromWord8 (gf256MulAccT (toWord8 x, (toWord8 a, toWord8 b))) == x `xorI` refGf256Mul a b | x <- [0, 0x5a, 0xff], a <- [0 .. 255], b <- [0, 1, 0x53, 0xca, 0xff] ]
      xorI x y = sum [ 2 ^ i | i <- [0 .. 7 :: Int], odd (x `div` 2 ^ i) /= odd (y `div` 2 ^ i) ]
  say ("FIPS 197 4.2 products: " ++ show fipsOk)
  say ("GF(2^8) all 65536 products: " ++ show all8)
  say ("GF(2^4) all 256 products: " ++ show all4)
  say ("GF(2^8) multiply-accumulate sample: " ++ show acc8)
  say ("GF(2^8) log/antilog table, all 65536 products: " ++ show tab8)
  say ("GF(2^4) product table, all 256 products: " ++ show tab4)
  unless (fipsOk && all8 && all4 && acc8 && tab8 && tab4) exitFailure
  let base8 = measure (Prog (witness (toWord8 3, toWord8 5) >>> unit))
      mul8 = measure (Prog (witness (toWord8 3, toWord8 5) >>> gf256MulT >>> unit))
      baseA8 = measure (Prog (witness (toWord8 1, (toWord8 3, toWord8 5)) >>> unit))
      acc8m = measure (Prog (witness (toWord8 1, (toWord8 3, toWord8 5)) >>> gf256MulAccT >>> unit))
      base4 = measure (Prog (witness (toWord4 3, toWord4 5) >>> unit))
      mul4 = measure (Prog (witness (toWord4 3, toWord4 5) >>> gf16MulT >>> unit))
      baseA4 = measure (Prog (witness (toWord4 1, (toWord4 3, toWord4 5)) >>> unit))
      acc4m = measure (Prog (witness (toWord4 1, (toWord4 3, toWord4 5)) >>> gf16MulAccT >>> unit))
      row tag k b = say (tag ++ " cost_mwu=" ++ show (mCost k - mCost b) ++ " primitive_mwu=" ++ show (mCostBase k - mCostBase b) ++ " dag_nodes=" ++ show (mNodes k) ++ " program_bits=" ++ show (mProgBits k - mProgBits b))
  row "gf256_mul" mul8 base8
  row "gf256_mul_acc" acc8m baseA8
  row "gf16_mul" mul4 base4
  row "gf16_mul_acc" acc4m baseA4
  -- Candidate pricing: the same glue around a jet-shaped stub of the same type
  -- (an 8-bit multiply keeping the low byte, which jets to Multiply8).
  let stub8 :: (Core term) => term (Word8, Word8) Word8
      stub8 = Arith.multiply word8 >>> ih
  row "stub_multiply8_low" (measure (Prog (witness (toWord8 3, toWord8 5) >>> stub8 >>> unit))) base8
  row "stub_multiply8_low_acc" (measure (Prog (witness (toWord8 1, (toWord8 3, toWord8 5)) >>> (oh &&& (ih >>> stub8) >>> W.bitwise_xor word8) >>> unit))) baseA8
  row "gf256_mul_table" (measure (Prog (witness (toWord8 3, toWord8 5) >>> gf256MulTableT >>> unit))) base8
  row "gf256_mul_acc_table" (measure (Prog (witness (toWord8 1, (toWord8 3, toWord8 5)) >>> gf256MulAccTableT >>> unit))) baseA8
  row "gf16_mul_table" (measure (Prog (witness (toWord4 3, toWord4 5) >>> gf16MulTableT >>> unit))) base4
  row "gf16_mul_acc_table" (measure (Prog (witness (toWord4 1, (toWord4 3, toWord4 5)) >>> gf16MulAccTableT >>> unit))) baseA4
 where say s = putStrLn s >> hFlush stdout
