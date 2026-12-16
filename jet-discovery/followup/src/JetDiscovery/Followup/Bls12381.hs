{-# LANGUAGE ScopedTypeVariables, RankNTypes, NoMonomorphismRestriction #-}
-- | BLS12-381 kernels, modelled on JetDiscovery.Corpus.BN254:
--
-- * Fp (381-bit, in 512-bit words) and Fr (255-bit, in 256-bit words)
--   multiplication, Montgomery and plain;
-- * Fp2 multiplication;
-- * one Miller-loop doubling step with its tangent line evaluated into Fp12;
-- * the exact EIP-2537 G1ADD (0x0b) relation.
--
-- Arithmetic comes from "JetDiscovery.Followup.ZkField", so each kernel can be
-- built in the Montgomery, parameterized or field-specific form. The corpus
-- entries use the Montgomery form, the cheapest generic route on existing
-- jets. Vectors come from "JetDiscovery.Followup.Bls12381Ref", which
-- reproduces every typed go-ethereum EIP-2537 vector.
--
-- Outside the frozen registered corpus; compiled with -ifollowup/src.
module JetDiscovery.Followup.Bls12381
  ( blsFp, blsFr, blsFpMulSpec, blsFrMulSpec
  , G2A, MillerIn, MillerOut, millerDoubleT, mulLine, g1addT
  , entries, fpMulEntry, fp2MulEntry, millerEntry, g1addEntry
  , f12ToW, f2ToW
  ) where

import Prelude hiding (drop, take, not, and, or, subtract, Word)
import qualified Prelude as P
import Simplicity.Term.Core
import Simplicity.Programs.Bit
import Simplicity.Programs.Generic (eq)
import Simplicity.Ty.Word
import JetDiscovery.Lib.Bytes (konst)
import JetDiscovery.Tx
import JetDiscovery.Types
import JetDiscovery.Followup.ZkField
import qualified JetDiscovery.Followup.Bls12381Ref as R

-- Fields -----------------------------------------------------------------------

-- | The bls12_381_fp_multiply candidate: a * b mod p for the BLS12-381 base field.
blsFpMulSpec :: Assert term => term (Word512, Word512) Word512
blsFpMulSpec = (iden &&& konst (toWord512 R.pBLS)) >>> modMulSpec word512

-- | The bls12_381_fr_multiply candidate: a * b mod r for the BLS12-381 scalar field.
blsFrMulSpec :: Assert term => term (Word256, Word256) Word256
blsFrMulSpec = (iden &&& konst (toWord256 R.rBLS)) >>> modMulSpec word256

blsFp :: Impl -> PF Word512
blsFp i = PF "bls12-381-fp" word512 R.pBLS i (MulArrow blsFpMulSpec)

blsFr :: Impl -> PF Word256
blsFr i = PF "bls12-381-fr" word256 R.rBLS i (MulArrow blsFrMulSpec)

-- Miller doubling step -------------------------------------------------------------

type G2A a = (F2 a, F2 a)
-- | ((f, (T, P)), slope hint)
type MillerIn a = ((F12 a, (G2A a, (a, a))), F2 a)
type MillerOut a = (F12 a, G2A a)

-- | Multiply f by the line ((A + B v) + C v w), with A, B in Fp2 and C in Fp.
-- 12 Fp2 products and 12 Fp products.
mulLine :: (Assert term, TyC a) => PF a -> term (F12 a, ((F2 a, F2 a), a)) (F12 a)
mulLine pf = c0 &&& c1
 where
  g = ooh; h = oih; ab = ioh; c = iih
  sparseAB = (((ooh &&& ioh) >>> f2mul pf) `ad2` (((oiih &&& iih) >>> f2mul pf) >>> f2mulXi pf))
         &&& ((((ooh &&& iih) >>> f2mul pf) `ad2` ((oioh &&& ioh) >>> f2mul pf))
         &&& (((oioh &&& iih) >>> f2mul pf) `ad2` ((oiih &&& ioh) >>> f2mul pf)))
  scaleC = ((oh &&& ioh) >>> f2scale pf) &&& (((oh &&& iioh) >>> f2scale pf) &&& ((oh &&& iiih) >>> f2scale pf))
  ad2 x y = (x &&& y) >>> f2add pf
  ad6 x y = (x &&& y) >>> f6add pf
  gL0 = (g &&& ab) >>> sparseAB
  hL0 = (h &&& ab) >>> sparseAB
  hC = (c &&& h) >>> scaleC
  gC = (c &&& g) >>> scaleC
  c0 = ad6 gL0 (hC >>> f6mulV pf >>> f6mulV pf)
  c1 = ad6 (gC >>> f6mulV pf) hL0

-- | f' = f^2 l_{T,T}(P), T' = 2T, with the tangent slope lambda as a witness
-- hint checked by lambda * 2Y = 3X^2. The line is scaled by w^3 (see
-- 'R.lineDouble'). Twist points are affine.
millerDoubleT :: (Assert term, TyC a) => PF a -> term (MillerIn a) (MillerOut a)
millerDoubleT pf = (hintOk &&& ((iden &&& x3) >>> (fNew &&& tNew))) >>> ih
 where
  lam = ih; tX = oioh >>> oh; tY = oioh >>> ih; xp = oiih >>> oh; yp = oiih >>> ih
  ml = mul2 (f2mul pf); ad = add2 (f2add pf); sb = sub2 (f2sub pf)
  x2 = tX >>> f2sq pf
  hintOk = (ml lam (tY >>> f2dbl pf) &&& ad x2 (x2 >>> f2dbl pf)) >>> eq >>> verify
  x3 = sb (lam >>> f2sq pf) (tX >>> f2dbl pf)
  -- environment (input, x3)
  i t = take t
  lineA = sb (ml (i lam) (i tX)) (i tY)
  lineB = (i xp &&& i lam) >>> f2scale pf >>> f2neg pf
  fNew = ((take ooh >>> f12sq pf) &&& ((lineA &&& lineB) &&& i yp)) >>> mulLine pf
  tNew = ih &&& sb (ml (i lam) (sb (i tX) ih)) (i tY)

-- EIP-2537 G1ADD --------------------------------------------------------------------

type Aff a = (a, a)

-- | Checks a claimed G1ADD output against its input. Witness
-- ((P1, P2), (R, lambda)) with raw 64-byte field words; lambda is the slope
-- hint in the field's representation. Rules: every coordinate below p (this
-- covers the zero top 16 bytes), (0, 0) is infinity, any other point is on
-- y^2 = x^3 + 4; no subgroup check.
g1addT :: (Assert term, TyC a) => PF a -> term ((Aff a, Aff a), (Aff a, a)) ()
g1addT pf = (canon &&& ((conv &&& iih) >>> accept >>> verify)) >>> unit
 where
  cf t = t >>> canonicalF pf
  canon = (cf oooh &&& cf ooih) &&& ((cf oioh &&& cf oiih) &&& (cf iooh &&& cf ioih))
  cv t = t >>> toRep pf
  conv = ((cv oooh &&& cv ooih) &&& (cv oioh &&& cv oiih)) &&& (cv iooh &&& cv ioih)
  -- environment (((P1, P2), R), lambda), all in the field representation
  p1 = ooh >>> oh; p2 = ooh >>> ih; r = oih; lam = ih
  x1 = p1 >>> oh; y1 = p1 >>> ih; x2 = p2 >>> oh; y2 = p2 >>> ih
  ml = mul2 (fmul pf); ad = add2 (fadd pf); sb = sub2 (fsub pf)
  isZ t = (t &&& kraw pf 0) >>> eq
  isInf pt = and (isZ (pt >>> oh)) (isZ (pt >>> ih))
  eqT a b = (a &&& b) >>> eq
  onCurve pt = or (isInf pt) (eqT (pt >>> ih >>> fsq pf) (ad (ml (pt >>> oh >>> fsq pf) (pt >>> oh)) (kc pf 4)))
  three t = ad t (t >>> fdbl pf)
  lamOk = (eqT x1 x2 &&& iden) >>> cond (eqT (ml lam (y1 >>> fdbl pf)) (three (x1 >>> fsq pf)))
                                       (eqT (ml lam (sb x2 x1)) (sb y2 y1))
  x3 = sb (sb (lam >>> fsq pf) x1) x2
  y3 = sb (ml lam (sb x1 x3)) y1
  general = and lamOk (eqT r (x3 &&& y3))
  accept = and (and (onCurve p1) (onCurve p2))
         ((isInf p1 &&& iden) >>> cond (eqT r p2)
         ((isInf p2 &&& iden) >>> cond (eqT r p1)
         ((and (eqT x1 x2) (isZ (ad y1 y2)) &&& iden) >>> cond (isInf r) general)))

-- Witness conversion ------------------------------------------------------------------

f2ToW :: (Integer -> a) -> R.Fp2 -> F2 a
f2ToW t (a, b) = (t a, t b)

f12ToW :: (Integer -> a) -> R.Fp12 -> F12 a
f12ToW t ((a0, a1, a2), (b0, b1, b2)) = ((f2ToW t a0, (f2ToW t a1, f2ToW t a2)), (f2ToW t b0, (f2ToW t b1, f2ToW t b2)))

-- Entries ---------------------------------------------------------------------------

env0 = mkEnv (mkTx 2 [mkInput (dummyOutpoint 0) 1000 mempty 0] [mkOutput 900 mempty] 0) 0 defaultTap


-- | Fp or Fr multiply: checks canonical operands and the claimed product
-- (a b R^-1 mod p in Montgomery form, a b mod p in plain form).
fpMulEntry :: forall a. TyC a => String -> String -> (Integer -> a) -> PF a -> Entry
fpMulEntry ident title tw pf = Entry
  { entryId = ident
  , entryTitle = title
  , entrySpec = "BLS12-381 " ++ pfName pf ++ " multiplication; EIP-2537 field"
  , entryCategory = CrossChain
  , entryVectorSource = Derived "Haskell Integer product modulo the field prime; boundary and carry cases"
  , entryAssumptions = [ "canonical operands checked", "form: " ++ show (pfImpl pf), "kernel of pairing and KZG verification, not a verifier" ]
  , entryProgram = \((x, y), z) -> Prog $ witness ((tw x, tw y), tw z) >>>
      ((take oh >>> canonicalF pf) &&& (take ih >>> canonicalF pf) &&& ((take (fmul pf) &&& ih) >>> eq >>> verify)) >>> unit
  , entryVectors = [ Vector (show (x, y)) env0 ((x, y), expect x y) Accept | (x, y) <- ops ]
                ++ [ Vector "wrong product" env0 ((p - 1, p - 1), (expect (p - 1) (p - 1) + 1) `mod` p) Reject
                   , Vector "noncanonical operand" env0 ((p, 1), 0) Reject ]
  }
 where
  p = pfP pf
  expect x y = (x * y * (if pfImpl pf == Mont then inv (montR pf) else 1)) `mod` p
  inv a = powm (a `mod` p) (p - 2)
  powm _ 0 = 1
  powm b e = let h = powm b (e `div` 2) in (h * h * (if odd e then b else 1)) `mod` p
  ops = [(0, 0), (1, p - 1), (p - 1, p - 1), (2 ^ (wordSize (pfWord pf) - 140), p - 2), (fst R.g1Gen `mod` p, snd R.g1Gen `mod` p), (montR pf `mod` p, 1)]

fp2MulEntry :: PF Word512 -> Entry
fp2MulEntry pf = Entry
  { entryId = "followup-bls12381-fp2-multiply"
  , entryTitle = "BLS12-381 quadratic extension multiplication (u^2 = -1)"
  , entrySpec = "EIP-2537 Fp2"
  , entryCategory = CrossChain
  , entryVectorSource = Derived "Bls12381Ref Fp2 product, converted to the field representation"
  , entryAssumptions = [ "all four coefficients canonical and checked", "Karatsuba: 3 Fp products", "form: " ++ show (pfImpl pf) ]
  , entryProgram = \((x, y), z) -> Prog $ witness ((w x, w y), w z) >>>
      (((take (take oh) >>> canonicalF pf) &&& (take (take ih) >>> canonicalF pf)) &&& ((take (drop oh) >>> canonicalF pf) &&& (take (drop ih) >>> canonicalF pf))
       &&& ((take (f2mul pf) &&& ih) >>> eq >>> verify)) >>> unit
  , entryVectors = [ Vector (show i) env0 ((x, y), R.f2Mul x y) Accept | (i, (x, y)) <- zip [0 :: Int ..] ops ]
                ++ [ Vector "wrong imaginary part" env0 (((1, 2), (3, 4)), (R.pBLS - 5, 9)) Reject ]
  }
 where
  w (a, b) = (toWord512 (rep pf a), toWord512 (rep pf b))
  q = R.pBLS
  ops = [ ((1, 0), (0, 1)), ((0, 1), (0, 1)), ((q - 1, q - 1), (q - 1, q - 1)), (R.g1Gen, (fst R.g1Gen, 7)) ]

millerEntry :: PF Word512 -> Entry
millerEntry pf = Entry
  { entryId = "followup-bls12381-miller-double-step"
  , entryTitle = "BLS12-381 Miller-loop doubling step with tangent line in Fp12"
  , entrySpec = "BLS12-381 optimal ate Miller loop (as in EIP-2537 0x0f), one doubling step"
  , entryCategory = CrossChain
  , entryVectorSource = Derived "Bls12381Ref.millerDoubleRef; the same reference reproduces all typed EIP-2537 pairing vectors"
  , entryAssumptions = [ "affine twist point with a checked slope hint", "dense Fp12 squaring (2 Fp6 products), sparse line product", "all inputs canonical and checked", "form: " ++ show (pfImpl pf) ]
  , entryProgram = \((f, (t, pt)), (lam, (f', t'))) -> Prog
      (witness (((f12 f, (g2 t, (w (fst pt), w (snd pt)))), f2 lam), (f12 f', g2 t')) >>>
        ((take (take ((oh >>> canon12) &&& ((ioh >>> canonG2) &&& (iih >>> canonP))) &&& drop canon2) &&& ((take (millerDoubleT pf) &&& ih) >>> eq >>> verify)) >>> unit))
  , entryVectors = [ Vector n env0 (input, (lam, (f', t'))) Accept | (n, input, lam, f', t') <- cases ]
                ++ [ Vector "wrong slope hint" env0 (in0, (R.f2Add lam0 (1, 0), (f0', t0'))) Reject
                   , Vector "wrong f' coefficient" env0 (in0, (lam0, (bump f0', t0'))) Reject
                   , Vector "wrong doubled point" env0 (in0, (lam0, (f0', (fst t0', R.f2Neg (snd t0'))))) Reject ]
  }
 where
  w = toWord512 . rep pf
  f2 = f2ToW w
  f12 = f12ToW w
  g2 (x, y) = (f2 x, f2 y)
  cf = canonicalF pf
  canon2 = (oh >>> cf) &&& (ih >>> cf)
  canon6 = (oh >>> canon2) &&& ((ioh >>> canon2) &&& (iih >>> canon2))
  canon12 = (oh >>> canon6) &&& (ih >>> canon6)
  canonG2 = (oh >>> canon2) &&& (ih >>> canon2)
  canonP = (oh >>> cf) &&& (ih >>> cf)
  Just p2 = R.g1Mul (Just R.g1Gen) 2
  Just q3 = R.g2Mul (Just R.g2Gen) 3
  Just q5 = R.g2Mul (Just R.g2Gen) 5
  -- the reference loop's state after its first ten doublings
  mid = iterate (\(f, t) -> let (f', t', _) = R.millerDoubleRef f t p2 in (f', t')) (R.f12One, q3) !! 10
  dense = let [a, b, c, d, e, f, g, h, i, j, k, l] = P.take 12 (iterate (\x -> (x * 6364136223846793005 + 1442695040888963407) `mod` R.pBLS) 12345)
          in (((a, b), (c, d), (e, f)), ((g, h), (i, j), (k, l)))
  mk n f t pt = let (f', t', lam) = R.millerDoubleRef f t pt in (n, (f, (t, pt)), lam, f', t')
  cases = [ mk "first step: f = 1, T = G2, P = G1" R.f12One R.g2Gen R.g1Gen
          , mk "after ten doublings of (2 G1, 3 G2)" (fst mid) (snd mid) p2
          , mk "dense f, T = 5 G2, P = 2 G1" dense q5 p2 ]
  (_, in0, lam0, f0', t0') = head cases
  bump ((a, b, c), d) = ((R.f2Add a (0, 1), b, c), d)

g1addEntry :: PF Word512 -> [(String, ((Integer, Integer), (Integer, Integer)), Maybe (Integer, Integer))] -> Entry
g1addEntry pf geth = Entry
  { entryId = "followup-eip2537-bls12381-g1add"
  , entryTitle = "EIP-2537 BLS12-381 G1 addition precompile relation"
  , entrySpec = "EIP-2537 0x0b G1ADD"
  , entryCategory = CrossChain
  , entryVectorSource = Upstream "vendor-specs-followup/bls12381/blsG1Add.json and fail-blsG1Add.json plus derived failures"
  , entryAssumptions = [ "64-byte field words as witness; calldata length checks are outside the typed program"
                       , "slope is a witness hint checked by multiplication", "no subgroup check, as EIP-2537 G1ADD", "form: " ++ show (pfImpl pf) ]
  , entryProgram = \((a, b), (o, lam)) -> Prog $ witness ((pt a, pt b), (pt o, toWord512 lam)) >>> g1addT pf
  , entryVectors = [ Vector ("geth " ++ n) env0 ((a, b), (o', hint a b)) (if ok then Accept else Reject)
                   | (n, (a, b), o) <- geth, let ok = o /= Nothing, let o' = maybe (0, 0) id o ]
                ++ [ Vector "wrong claimed sum" env0 ((R.g1Gen, R.g1Gen), (bumpY (sumOf R.g1Gen R.g1Gen), hint R.g1Gen R.g1Gen)) Reject
                   , Vector "claimed infinity for G + G" env0 ((R.g1Gen, R.g1Gen), ((0, 0), hint R.g1Gen R.g1Gen)) Reject
                   , Vector "wrong slope hint" env0 ((R.g1Gen, R.g1Gen), (sumOf R.g1Gen R.g1Gen, (hint R.g1Gen R.g1Gen + 1) `mod` R.pBLS)) Reject ]
  }
 where
  pt (x, y) = (toWord512 x, toWord512 y)
  sumOf a b = maybe (0, 0) id (R.eip2537G1Add a b)
  bumpY (x, y) = (x, (y + 1) `mod` R.pBLS)
  -- slope in the field representation, or 0 where no slope is used
  hint (x1, y1) (x2, y2)
    | x1 >= R.pBLS || x2 >= R.pBLS || y1 >= R.pBLS || y2 >= R.pBLS = 0
    | (x1, y1) == (0, 0) || (x2, y2) == (0, 0) = 0
    | x1 == x2 && (y1 + y2) `mod` R.pBLS == 0 = 0
    | x1 == x2 = rep pf ((3 * x1 * x1 * R.fpInv (2 * y1)) `mod` R.pBLS)
    | otherwise = rep pf (((y2 - y1) * R.fpInv (x2 - x1)) `mod` R.pBLS)

entries :: [(String, ((Integer, Integer), (Integer, Integer)), Maybe (Integer, Integer))] -> [Entry]
entries geth =
  [ fpMulEntry "followup-bls12381-fp-multiply-montgomery" "BLS12-381 Fp Montgomery multiplication (R = 2^512)" toWord512 (blsFp Mont)
  , fpMulEntry "followup-bls12381-fp-multiply-plain" "BLS12-381 Fp multiplication with exact 1024-by-512-bit reduction" toWord512 (blsFp Param)
  , fpMulEntry "followup-bls12381-fr-multiply-montgomery" "BLS12-381 Fr Montgomery multiplication (R = 2^256)" toWord256 (blsFr Mont)
  , fpMulEntry "followup-bls12381-fr-multiply-plain" "BLS12-381 Fr multiplication with exact 512-by-256-bit reduction" toWord256 (blsFr Param)
  , fp2MulEntry (blsFp Mont)
  , millerEntry (blsFp Mont)
  , g1addEntry (blsFp Mont) geth
  ]
