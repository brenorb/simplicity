{-# LANGUAGE ScopedTypeVariables, RankNTypes, GADTs #-}
-- | The per-character kernel of a BOLT 11 invoice check: one step of the
-- bech32 checksum (BIP 173 @bech32_polymod@).  (Regrouping the 5-bit data
-- into the signed bytes is pure rewiring: 8 characters are 5 bytes.)
--
-- > b = chk >> 25;  chk = ((chk & 0x1ffffff) << 5) ^ v;  chk ^= GEN[i] for each set bit i of b
--
-- No existing jet covers it; each character costs one step.  A
-- whole invoice is a fold of 'polymodStepT' over the expanded prefix and the
-- data characters; tools/Bech32KernelSmoke.hs folds the same term (with the
-- (->) semantics) over every BOLT 11 example invoice and checks the result is
-- the bech32 constant 1.  Outside the frozen corpus; compiled with -ifollowup/src.
module JetDiscovery.Followup.Bech32Kernel
  ( polymodStepT, refPolymod, charset, expandHrp
  ) where

import Prelude hiding (drop, take, not, and, or)
import qualified Data.Bits as Bits
import Simplicity.Term.Core hiding (sum)
import Simplicity.Programs.Bit
import qualified Simplicity.Programs.Arith as Arith
import qualified Simplicity.Programs.Word as W
import Simplicity.Ty.Word hiding (Vector)
import qualified Simplicity.Ty.Word as TyW
import JetDiscovery.Lib.Bytes (konst)

gen :: [Integer]
gen = [0x3b6a57b2, 0x26508e6d, 0x1ea119fa, 0x3d4233dd, 0x2a1462b3]

charset :: String
charset = "qpzry9x8gf2tvdw0s3jn54khce6mua7l"

-- | Bit at position p counted from the most significant bit.
bitAt :: forall term v. (Core term, TyC v) => TyW.Vector Bit v -> Int -> term v Bit
bitAt TyW.SingleV _ = iden
bitAt (TyW.DoubleV v) p | p < TyW.vectorSize v = take (bitAt v p)
                        | otherwise = drop (bitAt v (p - TyW.vectorSize v))

-- | (chk, v) |-> next chk, for chk < 2^30 and v < 32.
polymodStepT :: forall term. Core term => term (Word32, Word32) Word32
polymodStepT = ((oh &&& konst (toWord32 (2 ^ (25 :: Int))) >>> Arith.div_mod word32) &&& ih)
           -- ((b, low), v)
           >>> (ooh &&& (((oih &&& konst (toWord32 32) >>> Arith.multiply word32 >>> ih) &&& ih) >>> W.bitwise_xor word32))
           >>> foldr1 (>>>) [ step i | i <- [0 .. 4] ] >>> ih
 where
  step :: Int -> term (Word32, Word32) (Word32, Word32)
  step i = (oh >>> bitAt word32 (31 - i)) &&& iden
       >>> cond (oh &&& ((ih &&& konst (toWord32 (gen !! i))) >>> W.bitwise_xor word32)) iden

-- Reference ----------------------------------------------------------------------

refPolymod :: [Integer] -> Integer
refPolymod = foldl step 1
 where
  step chk v = let b = chk `Bits.shiftR` 25
                   c = ((chk Bits..&. 0x1ffffff) `Bits.shiftL` 5) `Bits.xor` v
               in foldl (\a i -> if Bits.testBit b i then a `Bits.xor` (gen !! i) else a) c [0 .. 4]

expandHrp :: String -> [Integer]
expandHrp hrp = [ toInteger (fromEnum c) `Bits.shiftR` 5 | c <- hrp ] ++ [0] ++ [ toInteger (fromEnum c) Bits..&. 31 | c <- hrp ]
