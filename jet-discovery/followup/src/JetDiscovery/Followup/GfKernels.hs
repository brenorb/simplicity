{-# LANGUAGE ScopedTypeVariables, RankNTypes, GADTs #-}
-- | Binary-field multiplication kernels for the multivariate signature
-- families (UOV, MAYO), which evaluate a public quadratic map over a small
-- binary field:
--
-- * GF(2^8) with x^8 + x^4 + x^3 + x + 1 (the AES field; UOV, NIST round 2);
-- * GF(2^4) with x^4 + x + 1 (MAYO, NIST round 2).
--
-- No existing jet multiplies in a binary field, so each product is built from
-- shifts, conditional xors and the existing 4-/8-bit core jets.  The kernel is
-- carry-less Horner multiplication: one 'xtime' (multiply by x and reduce) and
-- one conditional xor per bit of the second operand.
--
-- 'mulAccT' is the inner step of public-map evaluation, acc + c * z, where c is
-- a public-key coefficient and z = s_i * s_j a monomial of the signature.
-- Outside the frozen corpus; compiled with -ifollowup/src.
module JetDiscovery.Followup.GfKernels
  ( gf256MulT, gf16MulT, gf256MulAccT, gf16MulAccT
  , gf256MulTableT, gf16MulTableT, gf256MulAccTableT, gf16MulAccTableT
  , refGf256Mul, refGf16Mul
  ) where

import Prelude hiding (drop, take, not, and, or)
import qualified Data.Bits as Bits
import qualified Data.List as L
import Simplicity.Term.Core
import Simplicity.Programs.Bit
import qualified Simplicity.Programs.Arith as Arith
import qualified Simplicity.Programs.Word as W
import Simplicity.Ty.Word hiding (Vector)
import qualified Simplicity.Ty.Word as TyW
import JetDiscovery.Lib.Bytes (konst)

-- | Multiply by x and reduce by the field polynomial's low part.
xtime :: forall term w. (Core term, TyC w) => TyW.Word w -> w -> term w w
xtime wd red = (iden &&& false) >>> W.full_shift wd TyW.SingleV
           >>> cond ((iden &&& konst red) >>> W.bitwise_xor wd) iden

-- | ((acc, a), bits of b, most significant first) |-> acc * x^|b| + a * b
horner :: forall term w v. (Core term, TyC w, TyC v) => TyW.Word w -> w -> TyW.Vector Bit v -> term ((w, w), v) w
horner wd red TyW.SingleV = ((ooh >>> xtime wd red) &&& oih) &&& ih
                          >>> (ih &&& oh) >>> cond (W.bitwise_xor wd) oh
horner wd red (TyW.DoubleV v) = (((oh &&& ioh) >>> horner wd red v) &&& oih) &&& iih >>> horner wd red v

gfMul :: forall term w. (Core term, TyC w) => TyW.Word w -> w -> term (w, w) w
gfMul wd red = ((unit >>> Arith.zero wd) &&& oh) &&& ih >>> horner wd red wd

gf256MulT :: Core term => term (Word8, Word8) Word8
gf256MulT = gfMul word8 (toWord8 0x1b)

gf16MulT :: Core term => term (Word4, Word4) Word4
gf16MulT = gfMul word4 (toWord4 0x3)

-- | (acc, (c, z)) |-> acc + c * z
gf256MulAccT :: Core term => term (Word8, (Word8, Word8)) Word8
gf256MulAccT = oh &&& (ih >>> gf256MulT) >>> W.bitwise_xor word8

gf16MulAccT :: Core term => term (Word4, (Word4, Word4)) Word4
gf16MulAccT = oh &&& (ih >>> gf16MulT) >>> W.bitwise_xor word4

-- Table lookups -------------------------------------------------------------------
--
-- Simplicity has no memory, but a constant table indexed by a k-bit word is a
-- depth-k tree of @case@ nodes with a constant at each leaf: evaluation walks
-- one path.  GF(2^8) uses log/antilog tables (256 + 512 entries; the program
-- grows by the tables), GF(2^4) one 256-entry product table.

-- | ((index bits, context), continuation per index value)
lookupCtx :: forall term v c w. (Core term, TyC v, TyC c, TyC w) => TyW.Vector Bit v -> (Integer -> term c w) -> term (v, c) w
lookupCtx TyW.SingleV k = cond (k 1) (k 0)
lookupCtx (TyW.DoubleV v) k = (ooh &&& (oih &&& ih)) >>> lookupCtx v (\i -> lookupCtx v (\j -> k (i * 2 ^ TyW.vectorSize v + j)))

table :: forall term v w. (Core term, TyC v, TyC w) => TyW.Vector Bit v -> (Integer -> w) -> term v w
table v f = (iden &&& unit) >>> lookupCtx v (\i -> konst (f i))

expTab, logTab :: [Integer]
expTab = L.take 255 (iterate (refGf256Mul 3) 1)
logTab = [ maybe 0 toInteger (lookup x (zip expTab [0 :: Int ..])) | x <- [0 .. 255] ]

-- | a * b = exp((log a + log b) mod 255), 0 if either is 0.
gf256MulTableT :: forall term. Core term => term (Word8, Word8) Word8
gf256MulTableT = (both &&& ((oh >>> lg) &&& (ih >>> lg) >>> Arith.add word8)) >>> cond ex (unit >>> konst (toWord8 0))
 where
  lg :: term Word8 Word8
  lg = table word8 (\i -> toWord8 (logTab !! fromInteger i))
  -- (carry, low byte) of log a + log b, a 9-bit index
  ex :: term (Bit, Word8) Word8
  ex = (oh &&& (ih &&& unit)) >>> lookupCtx TyW.SingleV (\c -> lookupCtx word8 (\j -> konst (toWord8 (expTab !! fromInteger ((c * 256 + j) `mod` 255)))))
  both = (oh >>> Arith.is_zero word8) &&& (ih >>> Arith.is_zero word8) >>> cond (unit >>> false) (not iden)

-- | One 256-entry table indexed by the pair (a, b).
gf16MulTableT :: Core term => term (Word4, Word4) Word4
gf16MulTableT = table word8 (\i -> toWord4 (refGf16Mul (i `div` 16) (i `mod` 16)))

gf256MulAccTableT :: Core term => term (Word8, (Word8, Word8)) Word8
gf256MulAccTableT = oh &&& (ih >>> gf256MulTableT) >>> W.bitwise_xor word8

gf16MulAccTableT :: Core term => term (Word4, (Word4, Word4)) Word4
gf16MulAccTableT = oh &&& (ih >>> gf16MulTableT) >>> W.bitwise_xor word4

-- Reference ----------------------------------------------------------------------

refMul :: Int -> Integer -> Integer -> Integer -> Integer
refMul bits poly a b = go a b 0
 where
  top = 2 ^ bits
  go _ 0 acc = acc
  go x y acc = go x' (y `div` 2) (if odd y then acc `Bits.xor` x else acc)
   where x2 = x * 2
         x' = if x2 >= top then (x2 - top) `Bits.xor` poly else x2

refGf256Mul, refGf16Mul :: Integer -> Integer -> Integer
refGf256Mul = refMul 8 0x1b
refGf16Mul = refMul 4 0x3
