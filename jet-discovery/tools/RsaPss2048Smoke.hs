-- | Check and measure followup/src/JetDiscovery/Followup/RsaPss2048.hs.
--
--   ghc -O1 -package-db dist-newstyle/packagedb/ghc-9.8.4 -package jet-discovery \
--       -ifollowup/src tools/RsaPss2048Smoke.hs
--
-- 1. The Integer reference (RFC 8017 step by step) agrees with Wycheproof's
--    expected result on all 103 cases, including the 4 with a signature that
--    is not 256 bytes long.
-- 2. Every 256-byte case gives its expected outcome in the Simplicity program.
-- 3. Static cost with existing jets, candidate overlays, ablations, and the
--    cost of one hinted modular multiplication on its own.
--
-- Arguments: @measure@ runs steps 1 and 3; @vectors K M@ runs step 2 on every
-- M-th vector starting at K (0-based), so M processes cover all vectors.
-- One vector takes about two minutes of evaluation.
module Main where
import Control.Monad (forM_, unless)
import System.Exit (exitFailure)
import System.IO (hFlush, stdout)
import System.Environment (getArgs)
import Simplicity.Term.Core
import Simplicity.Ty.Word (toWord2048)
import JetDiscovery.Types
import JetDiscovery.Run
import JetDiscovery.Lib.Bytes (konst)
import JetDiscovery.Followup.RsaPss2048

main :: IO ()
main = do
  args <- getArgs
  (k, cases) <- loadWycheproof
  let refOk = [ c | c <- cases, refVerify k c == cValid c ]
  say ("reference agrees with Wycheproof: " ++ show (length refOk) ++ "/" ++ show (length cases))
  unless (length refOk == length cases) $ do
    forM_ [ c | c <- cases, refVerify k c /= cValid c ] $ \c -> say ("  disagree tcId " ++ show (cId c) ++ " " ++ cComment c)
    exitFailure
  (e, _) <- entry
  case e of
    Entry ident _ _ _ _ _ make vectors -> do
      let first = make (vecWitness (head vectors))
          cmr = progCmr first
      say (ident ++ " CMR=" ++ show cmr)
      case args of
        ["vectors", ks, ms] -> do
          let shard = [ v | (i, v) <- zip [0 :: Int ..] vectors, i `mod` read ms == read ks ]
          results <- mapM (\res -> do
              say (vrName res ++ "\texpected=" ++ show (vrExpect res) ++ "\t" ++ vrNote res ++ "\tpass=" ++ show (vrOk res))
              return (vrOk res)) (runVectors make cmr shard)
          say ("vectors: " ++ show (length (filter id results)) ++ "/" ++ show (length results) ++ " pass")
          unless (and results) exitFailure
        ["measure"] -> measureAll k first
        _ -> error "usage: RsaPss2048Smoke measure | vectors K M"
 where
  measureAll k first = do
      let m = measure first
      report "program" m
      forM_ (mCandidateCosts m) $ \(name, (iso, occ, sites)) ->
        unless (sites == 0) $ say ("candidate " ++ name ++ " isolated_mwu=" ++ show iso ++ " occurrences=" ++ show occ ++ " sites=" ++ show sites)
      forM_ (mAblations m) $ \(name, cost) -> say ("ablation " ++ name ++ " mwu=" ++ show cost)
      let one = measure (Prog (unit >>> konst ((toWord2048 3, toWord2048 5), toWord2048 0) >>> modmulHintT (kN k) >>> unit))
      report "one_hinted_modmul" one
  say s = putStrLn s >> hFlush stdout
  report tag m = do
    say (tag ++ " cost_mwu=" ++ show (mCost m) ++ " primitive_mwu=" ++ show (mCostBase m) ++ " whatif_mwu=" ++ show (mCostWhatIf m))
    say (tag ++ " program_bits=" ++ show (mProgBits m) ++ " witness_bits=" ++ show (mWitBits m) ++ " dag_nodes=" ++ show (mNodes m))
    say (tag ++ " budget_max_fraction=" ++ show (fromIntegral (mCost m) / 1000 / fromIntegral budgetMax :: Double))
