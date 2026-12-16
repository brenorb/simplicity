{-# LANGUAGE ScopedTypeVariables, NoMonomorphismRestriction #-}
-- | BN254 base-field multiplication by the secp256k1 CRT-Montgomery route of
-- simple-groth16 (BlockstreamResearch/simple-groth16, groth/core/fp.py,
-- described in its docs/groth16.md "Field arithmetic"). Re-implemented here
-- from that description, not ported: the generator is not run or copied.
--
-- An element x is a 256-bit word X = x R mod p, R = p_s (the secp256k1 field
-- prime), not reduced below p. For words A, B with exact product S:
--
-- >  m = (S mod p_s) * (-p^-1 mod p_s)       mod p_s   (fe_multiply x 2)
-- >  Q = (S mod n_s + m p) * p_s^-1          mod n_s   (scalar_multiply x 3, scalar_add)
--
-- Q equals the exact (S + m p) / p_s, the Montgomery product, only while that
-- value is below n_s. simple-groth16's generator proves this for every
-- product from static bounds. This kernel enforces a sufficient local bound
-- instead: both operands below 2^254 (their two top bits are zero, the check
-- simple-groth16 applies to witness words). Then S + m p < 2^510.2 and Q is
-- below 2^254.2, so the result is always exact.
--
-- Also the BN254 field descriptor for the route comparison: its specific
-- multiply is the frozen bn254_fp_multiply candidate (JetDiscovery.Corpus.BN254.fpMul).
--
-- Outside the frozen registered corpus; compiled with -ifollowup/src.
module JetDiscovery.Followup.Bn254Crt
  ( pS, nS, crtMul, crtRef, bn254Fp, entries
  ) where

import Prelude hiding (drop, take, not, and, or, subtract, Word)
import Simplicity.Term.Core
import Simplicity.Programs.Bit
import Simplicity.Programs.Generic (eq)
import qualified Simplicity.Programs.LibSecp256k1.Lib as Secp
import qualified Simplicity.Programs.Arith as Arith
import Simplicity.Ty.Word
import JetDiscovery.Lib.Bytes (konst)
import JetDiscovery.Tx
import JetDiscovery.Types
import qualified JetDiscovery.Corpus.BN254 as BN254
import JetDiscovery.Followup.ZkField

pS, nS, pB, c1, c2 :: Integer
pS = 2 ^ (256 :: Int) - 2 ^ (32 :: Int) - 977
nS = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
pB = BN254.pBN254
c1 = negate (invMod pB pS) `mod` pS
c2 = invMod pS nS

invMod :: Integer -> Integer -> Integer
invMod a m = let (_, x, _) = egcd (a `mod` m) m in x `mod` m
 where
  egcd 0 b = (b, 0, 1)
  egcd x b = let (g, s, t) = egcd (b `mod` x) x in (g, t - (b `div` x) * s, s)

bn254Fp :: Impl -> PF Word256
bn254Fp i = PF "bn254-fp" word256 pB i (MulArrow BN254.fpMul)

k :: (Core term, TyC e) => Integer -> term e Word256
k = konst . toWord256

-- | The CRT-Montgomery product: 4 multiplication jets and 1 addition jet.
crtMul :: Core term => term (Word256, Word256) Word256
crtMul = (Secp.fe_multiply &&& Secp.scalar_multiply)
     >>> (ih &&& ((oh &&& k c1) >>> Secp.fe_multiply >>> (iden &&& k pB) >>> Secp.scalar_multiply))
     >>> Secp.scalar_add >>> (iden &&& k c2) >>> Secp.scalar_multiply

-- | The exact Montgomery quotient the kernel must return.
crtRef :: Integer -> Integer -> Integer
crtRef a b = let s = a * b; m = (s `mod` pS) * c1 `mod` pS in (s + m * pB) `div` pS

-- | Both top bits zero.
below254 :: Core term => term Word256 Bit
below254 = (iden &&& k (2 ^ (254 :: Int))) >>> lt256
 where lt256 = Arith.lt word256

entries :: [Entry]
entries = [crt, mont]
 where
  env = mkEnv (mkTx 2 [mkInput (dummyOutpoint 0) 1000 mempty 0] [mkOutput 900 mempty] 0) 0 defaultTap
  ops = [(0, 0), (1, 1), (pB - 1, pB - 1), (2 ^ (254 :: Int) - 1, 2 ^ (254 :: Int) - 1), (13 * pB `div` 10, pB + 12345), (pS `mod` pB, 7)]
  crt = Entry
    { entryId = "followup-bn254-fp-multiply-crt"
    , entryTitle = "BN254 base-field Montgomery multiply through the secp256k1 field and scalar jets (CRT)"
    , entrySpec = "simple-groth16 docs/groth16.md, Field arithmetic: two-modulus RNS Montgomery multiplication"
    , entryCategory = CrossChain
    , entryVectorSource = Derived "Haskell Integer (A B + m p) / p_s with m = (A B mod p_s)(-p^-1) mod p_s"
    , entryAssumptions = [ "operands below 2^254 checked, which makes the n_s-residue result exact"
                         , "output is a Montgomery word congruent to A B p_s^-1 mod p, not reduced below p"
                         , "kernel of simple-groth16's BN254 Groth16 and fflonk verifiers" ]
    , entryProgram = \((a, b), q) -> Prog $ witness ((toWord256 a, toWord256 b), toWord256 q) >>>
        ((take (oh >>> below254 >>> verify) &&& take (ih >>> below254 >>> verify)) &&& ((take crtMul &&& ih) >>> eq >>> verify)) >>> unit
    , entryVectors = [ Vector (show (a, b)) env ((a, b), crtRef a b) Accept | (a, b) <- ops ]
                  ++ [ Vector "congruent but not the exact quotient (Q + p)" env ((pB - 1, pB - 1), crtRef (pB - 1) (pB - 1) + pB) Reject
                     , Vector "operand at 2^254 (outside the exactness bound)" env ((2 ^ (254 :: Int), 3), crtRef (2 ^ (254 :: Int)) 3) Reject ]
    }
  pf = bn254Fp Mont
  r = montR pf
  mont = Entry
    { entryId = "followup-bn254-fp-multiply-montgomery"
    , entryTitle = "BN254 base-field Montgomery multiplication (R = 2^256) from 256-bit word arithmetic"
    , entrySpec = "EIP-196/197 base field"
    , entryCategory = CrossChain
    , entryVectorSource = Derived "Haskell Integer a b R^-1 mod p"
    , entryAssumptions = [ "canonical operands checked", "output canonical", "same ZkField Montgomery form as the BLS12-381 kernels" ]
    , entryProgram = \((a, b), q) -> Prog $ witness ((toWord256 a, toWord256 b), toWord256 q) >>>
        ((take oh >>> canonicalF pf) &&& (take ih >>> canonicalF pf) &&& ((take (fmul pf) &&& ih) >>> eq >>> verify)) >>> unit
    , entryVectors = [ Vector (show (a, b)) env ((a, b), a * b * invMod r pB `mod` pB) Accept | (a, b) <- ops, a < pB, b < pB ]
                  ++ [ Vector "wrong product" env ((pB - 1, pB - 1), 1) Reject, Vector "noncanonical operand" env ((pB, 1), 0) Reject ]
    }
