-- | Check and measure followup/src/JetDiscovery/Followup/Bip340Batch.hs.
--
--   ghc -O1 -package-db dist-newstyle/packagedb/ghc-9.8.4 -package jet-discovery \
--       -ifollowup/src tools/Bip340BatchSmoke.hs
--
-- 1. Every vector gives its expected outcome.
-- 2. Static cost of the batch program, and of the same four signatures checked
--    one by one with bip_0340_verify (the baseline the batch must beat).
module Main where
import Prelude hiding (take, drop)
import Control.Monad (forM_, unless)
import System.Exit (exitFailure)
import System.IO (hFlush, stdout)
import Simplicity.Term.Core
import qualified Simplicity.Programs.LibSecp256k1.Lib as Secp
import JetDiscovery.Types
import JetDiscovery.Run
import JetDiscovery.Followup.Bip340Batch

main :: IO ()
main = do
  vectors <- batchVectors
  let first = batchProgram (vecWitness (head vectors))
      cmr = progCmr first
  say ("bip340-batch-verification-4 CMR=" ++ show cmr)
  results <- mapM (\res -> do
      say (vrName res ++ "\texpected=" ++ show (vrExpect res) ++ "\t" ++ vrNote res ++ "\tpass=" ++ show (vrOk res))
      return (vrOk res)) (runVectors batchProgram cmr vectors)
  say ("vectors: " ++ show (length (filter id results)) ++ "/" ++ show (length results) ++ " pass")
  unless (and results) exitFailure
  let m = measure first
      four = Prog (witness (vecWitness (head vectors)) >>> (take (take shaped &&& drop shaped) &&& drop (take shaped &&& drop shaped)) >>> unit)
      mf = measure four
  say ("batch cost_mwu=" ++ show (mCost m) ++ " primitive_mwu=" ++ show (mCostBase m) ++ " whatif_mwu=" ++ show (mCostWhatIf m))
  say ("batch program_bits=" ++ show (mProgBits m) ++ " witness_bits=" ++ show (mWitBits m) ++ " dag_nodes=" ++ show (mNodes m))
  say ("batch budget_max_fraction=" ++ show (fromIntegral (mCost m) / 1000 / fromIntegral budgetMax :: Double))
  say ("four_bip_0340_verify cost_mwu=" ++ show (mCost mf))
  forM_ (mCandidateCosts m) $ \(name, (iso, occ, sites)) ->
    unless (sites == 0) $ say ("candidate " ++ name ++ " isolated_mwu=" ++ show iso ++ " occurrences=" ++ show occ ++ " sites=" ++ show sites)
  forM_ (mAblations m) $ \(name, c) -> say ("ablation " ++ name ++ " mwu=" ++ show c)
 where say s = putStrLn s >> hFlush stdout

-- | item (pk, (m, (r, s))) |-> bip_0340_verify ((pk, m), (r, s))
shaped :: Assert term => term Item ()
shaped = (oh &&& ioh) &&& iih >>> Secp.bip_0340_verify
