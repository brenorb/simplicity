-- | Check the BLS12-381 Integer reference against published data.
--
--   ghc -O1 -rtsopts -package-db dist-newstyle/packagedb/ghc-9.8.4 -package jet-discovery \
--       -ifollowup/src -outputdir dist-newstyle/followup-build -o dist-newstyle/followup-build/bls12381-ref-check \
--       tools/Bls12381RefCheck.hs
--
-- Run from jet-discovery/ after python3 tools/bls12381_vectors.py. Exits
-- non-zero on any mismatch.
module Main where
import Control.Monad (unless)
import Data.Maybe (catMaybes)
import System.Exit (exitFailure)
import System.IO (hFlush, stdout)
import JetDiscovery.Followup.Bls12381Ref

hexI :: String -> Integer
hexI s = read ("0x" ++ s)

splitOn :: Char -> String -> [String]
splitOn c s = case break (== c) s of (a, []) -> [a]; (a, _:rest) -> a : splitOn c rest

say :: String -> IO ()
say s = putStrLn s >> hFlush stdout

check :: String -> Bool -> IO Bool
check name ok = say ((if ok then "PASS " else "FAIL ") ++ name) >> return ok

chunks :: Int -> [a] -> [[a]]
chunks _ [] = []
chunks n xs = take n xs : chunks n (drop n xs)

main :: IO ()
main = do
  rows <- map (splitOn '\t') . drop 1 . lines <$> readFile "reports/data/followup-bls12381-vectors.tsv"
  let g1 = Just g1Gen
      g2 = Just g2Gen
      e = pairing g1Gen g2Gen
  consts <- sequence
    [ check "G1 generator on y^2 = x^3 + 4" (g1OnCurve g1Gen)
    , check "G2 generator on the twist y^2 = x^3 + 4(1+u)" (g2OnCurve g2Gen)
    , check "r * G1 = infinity" (g1Mul g1 rBLS == Nothing)
    , check "r * G2 = infinity" (g2Mul g2 rBLS == Nothing)
    , check "p and r from the BLS polynomials in x" (pBLS == ((xBLS - 1) ^ (2 :: Int) * (xBLS ^ (4 :: Int) - xBLS ^ (2 :: Int) + 1)) `div` 3 + xBLS
                                                    && rBLS == xBLS ^ (4 :: Int) - xBLS ^ (2 :: Int) + 1)
    , check "e(G1, G2) /= 1" (e /= f12One)
    , check "e(G1, G2)^r = 1" (f12Pow e rBLS == f12One)
    , check "e(2 G1, 3 G2) = e(G1, G2)^6" (case (g1Mul g1 2, g2Mul g2 3) of
                                              (Just a, Just b) -> pairing a b == f12Pow e 6
                                              _ -> False)
    ]
  addOk <- mapM (\r -> case r of
      ["g1add", n, ops, out] | not (null ops) -> do
        let [x1, y1, x2, y2] = map hexI (splitOn ',' ops)
            expect = case out of
              'E':'R':'R':'O':'R':':':_ -> Nothing
              _ -> let [ox, oy] = map hexI (splitOn ',' out) in Just (ox, oy)
        Just <$> check ("g1add " ++ n) (eip2537G1Add (x1, y1) (x2, y2) == expect)
      ["g1add", n, "", _] -> say ("SKIP g1add " ++ n ++ " (input length; no fixed-type witness)") >> return Nothing
      _ -> return Nothing) rows
  pairOk <- mapM (\r -> case r of
      ["pair", n, k, ops, out] | k /= "0" -> do
        let ws = map hexI (splitOn ',' ops)
            ins = [ ((a, b), ((c, d), (f, g))) | [a, b, c, d, f, g] <- chunks 6 ws ]
            expect = case out of "1" -> Just True; "0" -> Just False; _ -> Nothing
        Just <$> check ("pairing " ++ n ++ " (" ++ k ++ " pairs)") (eip2537Pairing ins == expect)
      ["pair", n, _, _, _] -> say ("SKIP pairing " ++ n ++ " (input length; no fixed-type witness)") >> return Nothing
      _ -> return Nothing) rows
  let results = consts ++ catMaybes addOk ++ catMaybes pairOk
      ok = and results
  say ("Integer reference: " ++ show (length (filter id results)) ++ "/" ++ show (length results) ++ " checks pass ("
       ++ show (length (catMaybes addOk)) ++ " G1ADD, " ++ show (length (catMaybes pairOk)) ++ " pairing, " ++ show (length consts) ++ " constants)")
  unless ok exitFailure
