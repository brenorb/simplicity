{-# LANGUAGE RankNTypes, ScopedTypeVariables #-}
-- | Reference tests for the zero-knowledge candidate specifications
-- (followup/src/JetDiscovery/Followup/ZkOverlay.hs): evaluate each
-- specification with the Haskell Simplicity semantics (Kleisli Maybe) and
-- compare it with its Integer meaning on edge and pseudo-random vectors.
--
--   ghc -O1 -package-db dist-newstyle/packagedb/ghc-9.8.4 -package jet-discovery \
--       -ifollowup/src -outputdir dist-newstyle/followup-build-check -o dist-newstyle/followup-build/zk-candidate-check \
--       tools/ZkCandidateCheck.hs
--
-- Run from jet-discovery/: zk-candidate-check > reports/data/followup-zk-candidate-check.txt
-- Exit status 1 if any vector disagrees.
module Main where

import Control.Arrow (Kleisli(..))
import Control.Monad (forM, unless)
import System.Exit (exitFailure)
import Simplicity.Ty.Word
import qualified Simplicity.Programs.Arith as Arith
import JetDiscovery.Followup.ZkField (modMulSpec, modAddSpec, modSubSpec)
import JetDiscovery.Followup.Bls12381 (blsFpMulSpec, blsFrMulSpec)
import JetDiscovery.Followup.Bls12381Ref (pBLS, rBLS)
import JetDiscovery.Followup.Bn254Crt (pS)
import qualified JetDiscovery.Corpus.BN254 as BN254

run :: Kleisli Maybe a b -> a -> Maybe b
run = runKleisli

bit :: Integer -> Either () ()
bit 0 = Left ()
bit _ = Right ()

unbit :: Either () () -> Integer
unbit (Left ()) = 0
unbit (Right ()) = 1

-- | Deterministic pseudo-random n-bit integers (64-bit LCG, concatenated).
prng :: Int -> Integer -> [Integer]
prng n seed = go seed
 where
  step s = (6364136223846793005 * s + 1442695040888963407) `mod` 2 ^ (64 :: Int)
  limbs = (n + 63) `div` 64
  go s = let ss = take limbs (drop 1 (iterate step s))
             v = foldl (\acc x -> acc * 2 ^ (64 :: Int) + x) 0 ss `mod` 2 ^ n
         in v : go (last ss)

-- | Edge operands, then random ones.
operands :: Int -> [Integer] -> Integer -> [Integer]
operands n extra seed = [0, 1, 2, 2 ^ n - 1, 2 ^ (n - 1)] ++ extra ++ take 6 (prng n seed)

pairs :: [Integer] -> [(Integer, Integer)]
pairs xs = [ (a, b) | (i, a) <- zip [0 :: Int ..] xs, (j, b) <- zip [0 ..] xs, (i + j) `mod` 3 == 0 ]

-- | Check one candidate: name, vectors, evaluation, Integer meaning.
check :: (Show i, Eq o, Show o) => String -> [i] -> (i -> Maybe o) -> (i -> o) -> IO Bool
check name vs eval ref = do
  bad <- fmap concat . forM vs $ \v ->
    let got = eval v; want = ref v in
    return [ (v, got, want) | got /= Just want ]
  putStrLn (name ++ ": " ++ show (length vs - length bad) ++ "/" ++ show (length vs) ++ " agree")
  mapM_ (\(v, g, w) -> putStrLn ("  MISMATCH " ++ show v ++ " got " ++ show g ++ " want " ++ show w)) (take 5 bad)
  return (null bad)

main :: IO ()
main = do
  let m256 = [BN254.pBN254, rBLS, pS, 3]
      m512 = [pBLS, 2 ^ (511 :: Int) + 187, 3]
      ops256 = operands 256 (map (subtract 1) m256) 1
      ops512 = operands 512 (map (subtract 1) m512) 2
      w256 = toWord256; f256 = fromWord256
      w512 = toWord512; f512 = fromWord512
      modsOf ms = 0 : 1 : ms
      triples ops ms = [ ((a, b), m) | ((a, b), k) <- zip (pairs ops) (cycle (modsOf ms ++ [2 ^ (64 :: Int) + 13])), let m = k ]
      addRef n ((a, b), m) = let t = a + b in if t >= m then (t - m) `mod` 2 ^ n else t
      subRef n ((a, b), m) = if a >= b then a - b else (a - b + m) `mod` 2 ^ n
      mulRef n ((a, b), m) = if m == 0 then (a * b) `mod` 2 ^ n else (a * b) `mod` m
      cin = [0, 1] :: [Integer]
  rs <- sequence
    [ check "full_add_256" [ (c, ab) | c <- cin, ab <- pairs ops256 ]
        (\(c, (a, b)) -> (\(o, s) -> (unbit o, f256 s)) <$> run (Arith.full_add word256) (bit c, (w256 a, w256 b)))
        (\(c, (a, b)) -> let t = a + b + c in (t `div` 2 ^ (256 :: Int), t `mod` 2 ^ (256 :: Int)))
    , check "full_subtract_256" [ (c, ab) | c <- cin, ab <- pairs ops256 ]
        (\(c, (a, b)) -> (\(o, s) -> (unbit o, f256 s)) <$> run (Arith.full_subtract word256) (bit c, (w256 a, w256 b)))
        (\(c, (a, b)) -> let t = a - b - c in (if t < 0 then 1 else 0, t `mod` 2 ^ (256 :: Int)))
    , check "lt_256" (pairs ops256)
        (\(a, b) -> unbit <$> run (Arith.lt word256) (w256 a, w256 b))
        (\(a, b) -> if a < b then 1 else 0)
    , check "full_add_512" [ (c, ab) | c <- cin, ab <- pairs ops512 ]
        (\(c, (a, b)) -> (\(o, s) -> (unbit o, f512 s)) <$> run (Arith.full_add word512) (bit c, (w512 a, w512 b)))
        (\(c, (a, b)) -> let t = a + b + c in (t `div` 2 ^ (512 :: Int), t `mod` 2 ^ (512 :: Int)))
    , check "full_subtract_512" [ (c, ab) | c <- cin, ab <- pairs ops512 ]
        (\(c, (a, b)) -> (\(o, s) -> (unbit o, f512 s)) <$> run (Arith.full_subtract word512) (bit c, (w512 a, w512 b)))
        (\(c, (a, b)) -> let t = a - b - c in (if t < 0 then 1 else 0, t `mod` 2 ^ (512 :: Int)))
    , check "lt_512" (pairs ops512)
        (\(a, b) -> unbit <$> run (Arith.lt word512) (w512 a, w512 b))
        (\(a, b) -> if a < b then 1 else 0)
    , check "full_multiply_512" (zip (pairs ops512) (pairs (reverse ops512)))
        (\((a, b), (c, d)) -> fromWord1024 <$> run (Arith.full_multiply word512) ((w512 a, w512 b), (w512 c, w512 d)))
        (\((a, b), (c, d)) -> a * b + c + d)
    , check "full_multiply_256" (zip (pairs ops256) (pairs (reverse ops256)))
        (\((a, b), (c, d)) -> fromWord512 <$> run (Arith.full_multiply word256) ((w256 a, w256 b), (w256 c, w256 d)))
        (\((a, b), (c, d)) -> a * b + c + d)
    , check "div_mod_1024" (take 16 [ (x * 2 ^ (512 :: Int) + y, d) | (x, y) <- pairs ops512, d <- [0, pBLS, 3, x * 2 ^ (300 :: Int) + 1] ])
        (\(n, d) -> (\(q, r) -> (fromWord1024 q, fromWord1024 r)) <$> run (Arith.div_mod word1024) (toWord1024 n, toWord1024 d))
        (\(n, d) -> if d == 0 then (0, n) else n `divMod` d)
    , check "mod_multiply_256" (triples ops256 m256)
        (\((a, b), m) -> f256 <$> run (modMulSpec word256) ((w256 a, w256 b), w256 m)) (mulRef 256)
    , check "mod_multiply_512" (take 24 (triples ops512 m512))
        (\((a, b), m) -> f512 <$> run (modMulSpec word512) ((w512 a, w512 b), w512 m)) (mulRef 512)
    , check "mod_add_256" (triples ops256 m256)
        (\((a, b), m) -> f256 <$> run (modAddSpec word256) ((w256 a, w256 b), w256 m)) (addRef 256)
    , check "mod_subtract_256" (triples ops256 m256)
        (\((a, b), m) -> f256 <$> run (modSubSpec word256) ((w256 a, w256 b), w256 m)) (subRef 256)
    , check "mod_add_512" (triples ops512 m512)
        (\((a, b), m) -> f512 <$> run (modAddSpec word512) ((w512 a, w512 b), w512 m)) (addRef 512)
    , check "mod_subtract_512" (triples ops512 m512)
        (\((a, b), m) -> f512 <$> run (modSubSpec word512) ((w512 a, w512 b), w512 m)) (subRef 512)
    , check "bls12_381_fp_multiply" (take 24 (pairs ops512))
        (\(a, b) -> f512 <$> run blsFpMulSpec (w512 a, w512 b)) (\(a, b) -> (a * b) `mod` pBLS)
    , check "bls12_381_fr_multiply" (pairs ops256)
        (\(a, b) -> f256 <$> run blsFrMulSpec (w256 a, w256 b)) (\(a, b) -> (a * b) `mod` rBLS)
    ]
  unless (and rs) exitFailure
