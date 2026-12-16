{-# LANGUAGE GADTs, ScopedTypeVariables, RankNTypes #-}
{-# OPTIONS_GHC -fsimpl-tick-factor=1000 -funfolding-case-threshold=1 -funfolding-case-scaling=5 #-}
-- Field operations and both transforms are jet-substituted once (NOINLINE
-- wrappers, as in JetDiscovery.Corpus.MlDsaNtt) so the Haskell term is shared;
-- this changes neither the Simplicity expression nor its cost.
-- | Falcon-512 verification core: the arithmetic of Falcon's Verify
-- (Falcon specification v1.2, Algorithm 16, steps 5-7) for one public key h.
--
-- > s1 = c - s2 * h   mod (q, x^512 + 1),   q = 12289
-- > accept iff || (s1, s2) ||^2 <= floor(beta^2) = 34034726
--
-- with coefficients centred into (-q/2, q/2].  The product uses a 512-point
-- negacyclic NTT: NTT(s2) (9 stages, 2304 butterflies), a pointwise product
-- with NTT(h) (a policy constant, as h is fixed), and the inverse NTT with its
-- 1/512 scale.  Inputs are the hash point c and the decoded s2 as residues
-- 0..q-1.  Not included, and estimated separately in
-- reports/CORPUS-EXPANSION.md: HashToPoint (SHAKE256 with rejection sampling)
-- and the decompression of the signature.
--
-- Coefficients are 32-bit words, as in the frozen ML-DSA NTT
-- (JetDiscovery.Corpus.MlDsaNtt); a product is Multiply32 then a 64-bit
-- division by q.  (16-bit words would fit q = 12289, but jet substitution of
-- the 16-bit transform did not finish: over 30 GB before the CMR.)  Outside
-- the frozen corpus; compiled with -ifollowup/src.
module JetDiscovery.Followup.FalconCore
  ( entry, falconVectors, q, n, normBound, zeta, refMulNegacyclic, refNorm, refAccept, forwardRef, inverseRef
  ) where

import Prelude hiding (drop, take, not, and, or)
import qualified Data.List as L
import Data.Bits (testBit)
import Simplicity.Term.Core hiding (sum)
import Simplicity.Programs.Bit
import Simplicity.Programs.Generic (eq)
import qualified Simplicity.Programs.Arith as A
import Simplicity.Ty.Word hiding (Vector)
import qualified Simplicity.Ty.Word as Ty
import Simplicity.Bitcoin.Term (Simplicity)
import qualified Simplicity.Bitcoin.Jets as J
import JetDiscovery.Lib.Bytes (konst, failure)
import JetDiscovery.Tx
import JetDiscovery.Types

q, n, normBound :: Integer
q = 12289
n = 512
normBound = 34034726

powMod :: Integer -> Integer -> Integer
powMod _ 0 = 1
powMod a e | even e = let h' = powMod a (e `div` 2) in h' * h' `mod` q
           | otherwise = a * powMod a (e - 1) `mod` q

-- | The smallest primitive 1024th root of unity modulo q (zeta^512 = -1).
zeta :: Integer
zeta = head [ z | z <- [2 ..], powMod z 512 == q - 1 ]

bitRev9 :: Int -> Integer
bitRev9 i = sum [ 2 ^ (8 - j) | j <- [0 .. 8], testBit i j ]

zetas :: [Integer]
zetas = [ powMod zeta (bitRev9 i) | i <- [0 .. 511] ]

invN :: Integer
invN = powMod n (q - 2)

-- Reference ----------------------------------------------------------------------

refMulNegacyclic :: [Integer] -> [Integer] -> [Integer]
refMulNegacyclic a b = [ sum [ term i j | i <- [0 .. 511], let j = (k - i) `mod` 512 ] `mod` q | k <- [0 .. 511] ]
 where term i j = let p = (a !! i) * (b !! j) in if i + j >= 512 then negate p else p

centre :: Integer -> Integer
centre x = if x > q `div` 2 then x - q else x

refNorm :: [Integer] -> [Integer] -> Integer
refNorm s1 s2 = sum [ centre x ^ (2 :: Int) | x <- s1 ++ s2 ]

refAccept :: [Integer] -> [Integer] -> [Integer] -> Bool
refAccept h c s2 = refNorm s1 s2 <= normBound
 where s1 = zipWith (\a b -> (a - b) `mod` q) c (refMulNegacyclic s2 h)

-- Butterfly-order reference transforms (also used to precompute NTT(h)).
replace :: Int -> a -> [a] -> [a]
replace i v xs = L.take i xs ++ [v] ++ L.drop (i + 1) xs

forwardRef :: [Integer] -> [Integer]
forwardRef xs = L.foldl' stage xs [0 .. 8]
 where
  stage a d = L.foldl' block a [0 .. 2 ^ d - 1]
   where
    len = 256 `div` 2 ^ d
    block b i = L.foldl' pair b [2 * len * i .. 2 * len * i + len - 1]
     where z = zetas !! (2 ^ d + i)
           pair c j = let u = c !! j; t = z * (c !! (j + len)) `mod` q
                      in replace (j + len) ((u - t) `mod` q) (replace j ((u + t) `mod` q) c)

inverseRef :: [Integer] -> [Integer]
inverseRef xs = map (\x -> invN * x `mod` q) (L.foldl' stage xs [8, 7 .. 0])
 where
  stage a d = L.foldl' block a [0 .. 2 ^ d - 1]
   where
    len = 256 `div` 2 ^ d
    block b i = L.foldl' pair b [2 * len * i .. 2 * len * i + len - 1]
     where z = negate (zetas !! (2 ^ (d + 1) - 1 - i))
           pair c j = let u = c !! j; v = c !! (j + len)
                      in replace (j + len) (z * (u - v) `mod` q) (replace j ((u + v) `mod` q) c)

-- Simplicity ---------------------------------------------------------------------

type Poly = Vector512 Word32

k32 :: (Core t, TyC a) => Integer -> t a Word32
k32 = konst . toWord32

addRef, subRef, mulRef :: Assert t => t (Word32, Word32) Word32
addRef = A.add word32 >>> ih >>> ((iden &&& k32 q) >>> A.subtract word32) &&& iden >>> ((ooh &&& (ih &&& oih)) >>> cond oh ih)
subRef = A.subtract word32 >>> cond ((iden &&& k32 q) >>> A.add word32 >>> ih) iden
mulRef = A.multiply word32 &&& konst (toWord64 q) >>> A.div_mod word64 >>> ih >>> ih

{-# NOINLINE addWrapped #-}
addWrapped :: J.WrappedSimplicity (Word32, Word32) Word32
addWrapped = J.jetSubst addRef
{-# NOINLINE subWrapped #-}
subWrapped :: J.WrappedSimplicity (Word32, Word32) Word32
subWrapped = J.jetSubst subRef
{-# NOINLINE mulWrapped #-}
mulWrapped :: J.WrappedSimplicity (Word32, Word32) Word32
mulWrapped = J.jetSubst mulRef
addF, subF, mulF :: Simplicity t => t (Word32, Word32) Word32
addF = J.unwrap addWrapped
subF = J.unwrap subWrapped
mulF = J.unwrap mulWrapped

butterfly :: Simplicity t => Ty.Vector Word32 v -> Integer -> t (v, v) (v, v)
butterfly SingleV z = (oh &&& ((ih &&& k32 z) >>> mulF)) >>> (addF &&& subF)
butterfly (DoubleV v) z = (((ooh &&& ioh) >>> butterfly v z) &&& ((oih &&& iih) >>> butterfly v z))
                          >>> ((ooh &&& ioh) &&& (oih &&& iih))

inverseButterfly :: Simplicity t => Ty.Vector Word32 v -> Integer -> t (v, v) (v, v)
inverseButterfly SingleV z = addF &&& ((subF &&& k32 z) >>> mulF)
inverseButterfly (DoubleV v) z = (((ooh &&& ioh) >>> inverseButterfly v z) &&& ((oih &&& iih) >>> inverseButterfly v z))
                                 >>> ((ooh &&& ioh) &&& (oih &&& iih))

stage :: Simplicity t => Int -> Int -> Ty.Vector Word32 v -> t v v
stage 0 k (DoubleV v) = butterfly v (zetas !! k)
stage d k (DoubleV v) = take (stage (d - 1) (2 * k) v) &&& drop (stage (d - 1) (2 * k + 1) v)
stage _ _ SingleV = error "stage exceeds polynomial size"

invStage :: Simplicity t => Int -> Int -> Ty.Vector Word32 v -> t v v
invStage 0 k (DoubleV v) = inverseButterfly v (negate (zetas !! k) `mod` q)
invStage d k (DoubleV v) = take (invStage (d - 1) k v) &&& drop (invStage (d - 1) (k - 2 ^ (d - 1)) v)
invStage _ _ SingleV = error "inverse stage exceeds polynomial size"

forwardRefT, inverseRefT :: Simplicity t => t Poly Poly
forwardRefT = L.foldl' (>>>) iden [ stage d 1 vector512 | d <- [0 .. 8] ]
inverseRefT = L.foldl' (>>>) iden [ invStage d (2 ^ (d + 1) - 1) vector512 | d <- [8, 7 .. 0] ]
       >>> mapPoly vector512 ((iden &&& k32 invN) >>> mulF)

{-# NOINLINE forwardWrapped #-}
forwardWrapped :: J.WrappedSimplicity Poly Poly
forwardWrapped = J.jetSubst forwardRefT
{-# NOINLINE inverseWrapped #-}
inverseWrapped :: J.WrappedSimplicity Poly Poly
inverseWrapped = J.jetSubst inverseRefT
forwardT, inverseT :: Simplicity t => t Poly Poly
forwardT = J.unwrap forwardWrapped
inverseT = J.unwrap inverseWrapped

mapPoly :: Core t => Ty.Vector Word32 v -> t Word32 Word32 -> t v v
mapPoly SingleV f = f
mapPoly (DoubleV v) f = take (mapPoly v f) &&& drop (mapPoly v f)

-- | Pointwise product with a constant polynomial.
mulConst :: Simplicity t => Ty.Vector Word32 v -> [Integer] -> t v v
mulConst SingleV [c] = (iden &&& k32 c) >>> mulF
mulConst (DoubleV v) cs = let (a, b) = L.splitAt (length cs `div` 2) cs in take (mulConst v a) &&& drop (mulConst v b)
mulConst _ _ = error "mulConst size"

zipPoly :: (Core t, TyC w) => Ty.Vector Word32 v -> t (Word32, Word32) w -> t (w, w) w -> t (v, v) w
zipPoly SingleV f _ = f
zipPoly (DoubleV v) f comb = ((ooh &&& ioh) >>> zipPoly v f comb) &&& ((oih &&& iih) >>> zipPoly v f comb) >>> comb

-- | (c_i, p_i) |-> centre(c_i - p_i)^2 as a 32-bit word
sqDiff :: Simplicity t => t (Word32, Word32) Word32
sqDiff = subF >>> sqCentred

-- | x |-> centre(x)^2, x in 0..q-1 (shared once, like the field operations)
sqCentred :: Simplicity t => t Word32 Word32
sqCentred = J.unwrap sqWrapped
{-# NOINLINE sqWrapped #-}
sqWrapped :: J.WrappedSimplicity Word32 Word32
sqWrapped = J.jetSubst sqCentredRef

sqCentredRef :: Assert t => t Word32 Word32
sqCentredRef = (iden &&& (k32 q &&& iden >>> A.subtract word32 >>> ih)) >>> ((oh &&& ih) >>> A.lt word32) &&& iden
        >>> cond oh ih >>> (iden &&& iden) >>> A.multiply word32 >>> ih

-- | Sum with an overflow check: any 32-bit overflow already exceeds the bound.
addChecked :: Simplicity t => t (Word32, Word32) Word32
addChecked = J.unwrap addCheckedWrapped
{-# NOINLINE addCheckedWrapped #-}
addCheckedWrapped :: J.WrappedSimplicity (Word32, Word32) Word32
addCheckedWrapped = J.jetSubst (A.add word32 >>> cond failure iden)

sumSq :: Simplicity t => Ty.Vector Word32 v -> t v Word32
sumSq SingleV = sqCentred
sumSq (DoubleV v) = (take (sumSq v) &&& drop (sumSq v)) >>> addChecked

-- | ((c, s2)) |-> () iff ||(c - s2*h, s2)||^2 <= bound, for the policy key h.
verifyCoreT :: Simplicity t => [Integer] -> t (Poly, Poly) ()
verifyCoreT h = (oh &&& (ih >>> forwardT >>> mulConst vector512 (forwardRef h) >>> inverseT)) &&& ih
            >>> (oh >>> zipPoly vector512 sqDiff addChecked) &&& (ih >>> sumSq vector512) >>> addChecked
            >>> (konst (toWord32 normBound) &&& iden >>> A.lt word32) &&& unit >>> cond failure unit

-- Corpus entry -------------------------------------------------------------------

polyValue :: [Integer] -> Poly
polyValue xs | length xs /= 512 = error "512 coefficients"
             | otherwise = build vector512 (map toWord32 xs)
 where
  build :: Ty.Vector Word32 v -> [Word32] -> v
  build SingleV [x] = x
  build (DoubleV v) ys = let (a, b) = L.splitAt (length ys `div` 2) ys in (build v a, build v b)
  build _ _ = error "build"

-- | Deterministic pseudo-random small coefficients (linear congruential, seeded).
lcg :: Integer -> [Integer]
lcg s = L.tail (L.iterate (\x -> (x * 6364136223846793005 + 1442695040888963407) `mod` 2 ^ (64 :: Int)) s)

small :: Integer -> Integer -> [Integer]
small seed r = [ (x `div` 2 ^ (33 :: Int)) `mod` (2 * r + 1) - r | x <- L.take 512 (lcg seed) ]

entry :: Entry
entry = Entry
  { entryId = "falcon-512-verify-core"
  , entryTitle = "Falcon-512 verification arithmetic: s1 = c - s2*h mod (q, x^512+1) and the norm bound"
  , entrySpec = "Falcon specification v1.2 (2020-10-01), Algorithm 16 Verify, steps 5-7; q = 12289, n = 512, floor(beta^2) = 34034726"
  , entryCategory = PostQuantum
  , entryVectorSource = Derived "pseudo-random keys and short vectors; c = s1 + s2*h by the schoolbook negacyclic reference; accept/reject by the reference norm; NTT round trip and NTT product cross-checked against schoolbook in tools/FalconCoreSmoke.hs"
  , entryAssumptions =
      [ "one fixed public key h; NTT(h) is a policy constant"
      , "c (HashToPoint output) and s2 (decompressed signature) are witness inputs as residues 0..q-1; HashToPoint and decompression are not in this program and are estimated separately"
      , "dominant kernel only: no Falcon signature verification credit" ]
  , entryProgram = \(h, c, s2) -> Prog (witness (polyValue c, polyValue s2) >>> verifyCoreT h)
  , entryVectors = falconVectors
  }

falconVectors :: [Vector ([Integer], [Integer], [Integer])]
falconVectors = vectors
 where
  env = mkEnv (mkTx 2 [mkInput (dummyOutpoint 0) 1000 mempty 0] [mkOutput 900 mempty] 0) 0 defaultTap
  key = [ x `mod` q | x <- small 7 6000 ]
  mk name s1 s2 ok = let r1 = map (`mod` q) s1; r2 = map (`mod` q) s2
                         c = zipWith (\a b -> (a + b) `mod` q) r1 (refMulNegacyclic r2 key)
                     in Vector name env (key, c, r2) (if ok then Accept else Reject)
  vectors =
    [ mk "short (s1, s2), norm well below the bound" (small 11 100) (small 13 100) True
    , mk "short (s1, s2), second draw" (small 17 120) (small 19 120) True
    , mk "s2 = 0, s1 short" (small 23 150) (replicate 512 0) True
    , mk "norm just below the bound (all coefficients 182: 1024*182^2 = 33918976)" (replicate 512 182) (replicate 512 182) True
    , mk "norm just above the bound (all coefficients 183: 1024*183^2 = 34292736)" (replicate 512 183) (replicate 512 183) False
    , mk "long s1 (coefficients up to 2000)" (small 29 2000) (small 31 100) False
    , mk "long s2 (coefficients up to 2000)" (small 37 100) (small 41 2000) False
    , mk "s1 with coefficients near q/2 (centring)" (replicate 512 6144) (replicate 512 0) False
    ]
