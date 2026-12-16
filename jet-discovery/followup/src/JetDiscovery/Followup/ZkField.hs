{-# LANGUAGE GADTs, RankNTypes, ScopedTypeVariables, NoMonomorphismRestriction #-}
-- | Prime-field arithmetic for the zero-knowledge follow-up, written once and
-- instantiated three ways, so the same kernel can be priced on every route:
--
-- * 'Mont': Montgomery multiplication with R = 2^n for an n-bit word,
--   assembled from 'Arith.multiply', 'Arith.add' and 'Arith.subtract'. Jet
--   substitution lowers these to the existing 64-bit jets; the raw u256/u512
--   candidates replace them. This is the cheapest generic route on existing
--   jets that needs no bounds tracking: every value stays below p.
-- * 'Param': plain representation; a product is 'modMulSpec', the
--   parameterized @mod_multiply@ candidate, applied to the field prime.
-- * 'Specific': plain representation; a product is the field-specific
--   candidate's specification ('pfSpecific').
--
-- In all three, values are canonical (below p) and addition and subtraction
-- are 'modAddSpec' and 'modSubSpec' applied to p, the @mod_add@ and
-- @mod_subtract@ candidates. On existing jets each is one wide add and one
-- wide subtract.
--
-- The candidate specifications in this module are the reference expressions
-- of candidates/<name>/README.md; the overlay in
-- "JetDiscovery.Followup.ZkOverlay" matches them by identity Merkle root.
--
-- Outside the frozen registered corpus; compiled with -ifollowup/src.
module JetDiscovery.Followup.ZkField
  ( -- * Candidate specifications
    modMulSpec, modAddSpec, modSubSpec
    -- * Fields
  , Impl(..), PF(..), MulArrow(..), withImpl, montR, montPrime
  , rep, unrep, kraw, kc
  , fmul, fadd, fsub, fneg, fsq, fdbl, montMul, toRep, canonicalF
    -- * Extension fields
  , F2, F6, F12
  , f2add, f2sub, f2mul, f2sq, f2neg, f2dbl, f2mulXi, f2scale
  , f6add, f6sub, f6mul, f6mulV, f12sq
  , mul2, add2, sub2
  ) where

import Prelude hiding (drop, take, not, and, or, subtract, Word)
import Simplicity.Term.Core
import Simplicity.Programs.Bit
import qualified Simplicity.Programs.Arith as Arith
import Simplicity.Ty.Word
import JetDiscovery.Lib.Bytes (konst)

-- Candidate specifications ---------------------------------------------------------

-- | @mod_multiply_n((a, b), m)@ = (a * b) mod m, computed exactly from the
-- 2n-bit product. Total: every input is accepted; m = 0 returns the low half
-- of the product (the 'Arith.div_mod' convention for a zero divisor).
modMulSpec :: (Core term, TyC a) => Word a -> term ((a, a), a) a
modMulSpec w = ((oh >>> Arith.multiply w) &&& ((unit >>> Arith.zero w) &&& ih))
           >>> Arith.div_mod (DoubleV w) >>> ih >>> ih

-- | @mod_add_n((a, b), m)@: a + b, minus m once if the (n+1)-bit sum is at
-- least m, wrapped to n bits. Equals (a + b) mod m whenever a, b < m.
modAddSpec :: (Core term, TyC a) => Word a -> term ((a, a), a) a
modAddSpec w = ((oh >>> Arith.add w) &&& ih)
           >>> (iden &&& ((oih &&& ih) >>> Arith.subtract w))
           >>> (oooh &&& iden)
           >>> cond iih ((ioh &&& iden) >>> cond (take oih) iih)

-- | @mod_subtract_n((a, b), m)@: a - b, plus m if it borrowed, wrapped to n
-- bits. Equals (a - b) mod m whenever a, b < m.
modSubSpec :: (Core term, TyC a) => Word a -> term ((a, a), a) a
modSubSpec w = ((oh >>> Arith.subtract w) &&& ih)
           >>> (ooh &&& iden)
           >>> cond ((oih &&& ih) >>> Arith.add w >>> ih) oih

-- Fields ------------------------------------------------------------------------

data Impl = Mont | Param | Specific deriving (Eq, Show)

-- | A field-specific multiply, with its type fixed by the field's word.
newtype MulArrow a = MulArrow (forall term. Assert term => term (a, a) a)

data PF a = PF
  { pfName :: String
  , pfWord :: Word a
  , pfP :: Integer
  , pfImpl :: Impl
  , pfSpecific :: MulArrow a   -- ^ the field-specific candidate's specification
  }

withImpl :: Impl -> PF a -> PF a
withImpl i pf = pf { pfImpl = i }

montR :: PF a -> Integer
montR pf = 2 ^ wordSize (pfWord pf)

-- | -p^-1 mod R.
montPrime :: PF a -> Integer
montPrime pf = (negate (inverse (pfP pf) (montR pf))) `mod` montR pf
 where
  inverse a m = let (_, x, _) = egcd a m in x `mod` m
  egcd 0 b = (b, 0, 1)
  egcd a b = let (g, s, t) = egcd (b `mod` a) a in (g, t - (b `div` a) * s, s)

-- | The word that represents field element c.
rep :: PF a -> Integer -> Integer
rep pf c = case pfImpl pf of
  Mont -> (c * montR pf) `mod` pfP pf
  _ -> c `mod` pfP pf

unrep :: PF a -> Integer -> Integer
unrep pf x = case pfImpl pf of
  Mont -> (x * inv (montR pf `mod` pfP pf)) `mod` pfP pf
  _ -> x
 where inv a = powm a (pfP pf - 2)
       powm _ 0 = 1
       powm b e = let h = powm b (e `div` 2) in (h * h * (if odd e then b else 1)) `mod` pfP pf

-- | A raw word constant.
kraw :: (Core term, TyC a, TyC e) => PF a -> Integer -> term e a
kraw pf = konst . toWord (pfWord pf)

-- | The representation of a field constant.
kc :: (Core term, TyC a, TyC e) => PF a -> Integer -> term e a
kc pf = kraw pf . rep pf

montMul :: (Core term, TyC a) => PF a -> term (a, a) a
montMul pf = Arith.multiply w >>> (iden &&& mp) >>> sumHalves >>> canon
 where
  w = pfWord pf
  m = (ih &&& kraw pf (montPrime pf)) >>> Arith.multiply w >>> ih
  mp = (m &&& kraw pf (pfP pf)) >>> Arith.multiply w
  -- ((hi, lo), (mph, mpl)): T + m p is a multiple of R; its top half is
  -- hi + mph + carry(lo + mpl), below 2p.
  carry = (oih &&& iih) >>> Arith.add w >>> oh
  sumHalves = (carry &&& (ooh &&& ioh)) >>> Arith.full_add w >>> ih
  canon = (iden &&& ((iden &&& kraw pf (pfP pf)) >>> Arith.subtract w)) >>> (ioh &&& iden) >>> cond oh iih

fmul :: (Assert term, TyC a) => PF a -> term (a, a) a
fmul pf = case pfImpl pf of
  Mont -> montMul pf
  Param -> (iden &&& kraw pf (pfP pf)) >>> modMulSpec (pfWord pf)
  Specific -> case pfSpecific pf of MulArrow f -> f

fadd, fsub :: (Core term, TyC a) => PF a -> term (a, a) a
fadd pf = (iden &&& kraw pf (pfP pf)) >>> modAddSpec (pfWord pf)
fsub pf = (iden &&& kraw pf (pfP pf)) >>> modSubSpec (pfWord pf)

fneg, fdbl :: (Core term, TyC a) => PF a -> term a a
fneg pf = (kraw pf 0 &&& iden) >>> fsub pf
fdbl pf = (iden &&& iden) >>> fadd pf

fsq :: (Assert term, TyC a) => PF a -> term a a
fsq pf = (iden &&& iden) >>> fmul pf

-- | From a canonical plain word to the field's representation.
toRep :: (Assert term, TyC a) => PF a -> term a a
toRep pf = case pfImpl pf of
  Mont -> (iden &&& kraw pf ((montR pf * montR pf) `mod` pfP pf)) >>> montMul pf
  _ -> iden

-- | Assert a raw word is below p.
canonicalF :: (Assert term, TyC a) => PF a -> term a ()
canonicalF pf = (iden &&& kraw pf (pfP pf)) >>> Arith.lt (pfWord pf) >>> verify

-- Binary helpers on a shared input --------------------------------------------------

mul2, add2, sub2 :: (Assert term, TyC e, TyC x) => term (x, x) x -> term e x -> term e x -> term e x
mul2 op a b = (a &&& b) >>> op
add2 = mul2
sub2 = mul2

-- Fp2 = Fp[u]/(u^2 + 1) ------------------------------------------------------------

type F2 a = (a, a)

f2add, f2sub, f2mul :: (Assert term, TyC a) => PF a -> term (F2 a, F2 a) (F2 a)
f2add pf = ((ooh &&& ioh) >>> fadd pf) &&& ((oih &&& iih) >>> fadd pf)
f2sub pf = ((ooh &&& ioh) >>> fsub pf) &&& ((oih &&& iih) >>> fsub pf)
-- Karatsuba: 3 products.
f2mul pf = (iden &&& ((((ooh &&& ioh) >>> fmul pf) &&& ((oih &&& iih) >>> fmul pf))
                      &&& ((((ooh &&& oih) >>> fadd pf) &&& ((ioh &&& iih) >>> fadd pf)) >>> fmul pf)))
       >>> drop (((ooh &&& oih) >>> fsub pf) &&& ((((ih &&& ooh) >>> fsub pf) &&& oih) >>> fsub pf))

f2sq, f2neg, f2dbl, f2mulXi :: (Assert term, TyC a) => PF a -> term (F2 a) (F2 a)
-- (a + b)(a - b), 2ab: 2 products.
f2sq pf = ((fadd pf &&& fsub pf) >>> fmul pf) &&& (fmul pf >>> fdbl pf)
f2neg pf = (oh >>> fneg pf) &&& (ih >>> fneg pf)
f2dbl pf = (iden &&& iden) >>> f2add pf
-- multiply by xi = 1 + u
f2mulXi pf = fsub pf &&& fadd pf

-- | (k, a) -> k a for k in Fp.
f2scale :: (Assert term, TyC a) => PF a -> term (a, F2 a) (F2 a)
f2scale pf = ((oh &&& ioh) >>> fmul pf) &&& ((oh &&& iih) >>> fmul pf)

-- Fp6 = Fp2[v]/(v^3 - xi), as (c0, (c1, c2)) ------------------------------------------

type F6 a = (F2 a, (F2 a, F2 a))
type F12 a = (F6 a, F6 a)

f6add, f6sub :: (Assert term, TyC a) => PF a -> term (F6 a, F6 a) (F6 a)
f6add pf = ((ooh &&& ioh) >>> f2add pf) &&& (((oioh &&& iioh) >>> f2add pf) &&& ((oiih &&& iiih) >>> f2add pf))
f6sub pf = ((ooh &&& ioh) >>> f2sub pf) &&& (((oioh &&& iioh) >>> f2sub pf) &&& ((oiih &&& iiih) >>> f2sub pf))

f6mulV :: (Assert term, TyC a) => PF a -> term (F6 a) (F6 a)
f6mulV pf = (iih >>> f2mulXi pf) &&& (oh &&& ioh)

-- | Karatsuba-style: 6 Fp2 products.
f6mul :: (Assert term, TyC a) => PF a -> term (F6 a, F6 a) (F6 a)
f6mul pf = (iden &&& ((m ooh ioh &&& m oioh iioh) &&& m oiih iiih)) >>> (c0 &&& (c1 &&& c2))
 where
  m x y = (x &&& y) >>> f2mul pf
  a0 = take ooh; a1 = take oioh; a2 = take oiih
  b0 = take ioh; b1 = take iioh; b2 = take iiih
  v0 = drop ooh; v1 = drop oih; v2 = drop ih
  ad = add2 (f2add pf); sb = sub2 (f2sub pf); ml = mul2 (f2mul pf)
  c0 = ad v0 (sb (sb (ml (ad a1 a2) (ad b1 b2)) v1) v2 >>> f2mulXi pf)
  c1 = ad (sb (sb (ml (ad a0 a1) (ad b0 b1)) v0) v1) (v2 >>> f2mulXi pf)
  c2 = ad (sb (sb (ml (ad a0 a2) (ad b0 b2)) v0) v2) v1

-- | Complex squaring in Fp12 = Fp6[w]/(w^2 - v): 2 Fp6 products.
f12sq :: (Assert term, TyC a) => PF a -> term (F12 a) (F12 a)
f12sq pf = (iden &&& f6mul pf) >>> (c0 &&& c1)
 where
  g = take oh; h = take ih; t = drop iden
  ad = add2 (f6add pf); sb = sub2 (f6sub pf)
  c0 = sb (sb (mul2 (f6mul pf) (ad g h) (ad g (h >>> f6mulV pf))) t) (t >>> f6mulV pf)
  c1 = ad t t
