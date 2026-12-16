-- | Check and measure the zero-knowledge follow-up kernels:
-- followup/src/JetDiscovery/Followup/{Bls12381,Bn254Crt}.hs.
--
--   ghc -O1 -rtsopts -package-db dist-newstyle/packagedb/ghc-9.8.4 -package jet-discovery \
--       -ifollowup/src -outputdir dist-newstyle/followup-build -o dist-newstyle/followup-build/zk-kernel-smoke \
--       tools/ZkKernelSmoke.hs
--
-- Run from jet-discovery/: zk-kernel-smoke [ENTRY-ID ...] [--no-measure]
-- For each entry: its CMR, the static cost bound with existing Bitcoin jets
-- (and frozen-registry candidate overlays that match), and every vector's
-- outcome with a per-vector CMR check. Exits non-zero on any failure.
module Main where
import Control.Monad (forM_, unless)
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.IO (hFlush, stdout)
import JetDiscovery.Types
import JetDiscovery.Run
import JetDiscovery.Followup.Bls12381 (entries)
import qualified JetDiscovery.Followup.Bn254Crt as Crt

hexI :: String -> Integer
hexI s = read ("0x" ++ s)

splitOn :: Char -> String -> [String]
splitOn c s = case break (== c) s of (a, []) -> [a]; (a, _:rest) -> a : splitOn c rest

say :: String -> IO ()
say s = putStrLn s >> hFlush stdout

main :: IO ()
main = do
  allArgs <- getArgs
  let noMeasure = "--no-measure" `elem` allArgs
      args = filter (/= "--no-measure") allArgs
  rows <- map (splitOn '\t') . drop 1 . lines <$> readFile "reports/data/followup-bls12381-vectors.tsv"
  let geth = [ (n, ((x1, y1), (x2, y2)), out)
             | ["g1add", n, ops, o] <- rows, not (null ops)
             , let [x1, y1, x2, y2] = map hexI (splitOn ',' ops)
             , let out = case o of
                     'E':'R':'R':'O':'R':':':_ -> Nothing
                     _ -> let [a, b] = map hexI (splitOn ',' o) in Just (a, b) ]
  forM_ [ e | e@(Entry i _ _ _ _ _ _ _) <- entries geth ++ Crt.entries, null args || i `elem` args ] $ \(Entry ident _ _ _ _ _ make vectors) -> do
    let first = make (vecWitness (head vectors))
        cmr = progCmr first
    say (ident ++ " CMR=" ++ show cmr)
    unless noMeasure $ do
      let m = measure first
      say (ident ++ " cost_mwu=" ++ show (mCost m) ++ " program_bits=" ++ show (mProgBits m) ++ " witness_bits=" ++ show (mWitBits m) ++ " dag_nodes=" ++ show (mNodes m))
      forM_ (mCandidateCosts m) $ \(name, (iso, occ, sites)) ->
        unless (sites == 0) $ say (ident ++ " frozen-candidate " ++ name ++ " isolated_mwu=" ++ show iso ++ " occurrences=" ++ show occ)
    results <- mapM (\r -> do
        say (ident ++ "\t" ++ vrName r ++ "\texpected=" ++ show (vrExpect r) ++ "\t" ++ vrNote r ++ "\tpass=" ++ show (vrOk r))
        return (vrOk r)) (runVectors make cmr vectors)
    say (ident ++ " vectors: " ++ show (length (filter id results)) ++ "/" ++ show (length results) ++ " pass")
    unless (and results) exitFailure
