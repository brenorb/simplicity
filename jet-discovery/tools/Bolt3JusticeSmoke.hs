-- | Check and measure followup/src/JetDiscovery/Followup/Bolt3Justice.hs.
--
--   ghc -O1 -package-db dist-newstyle/packagedb/ghc-9.8.4 -package jet-discovery \
--       -ifollowup/src tools/Bolt3JusticeSmoke.hs
--
-- 1. The reference reproduces BOLT 3 Appendix D's five secrets and Appendix
--    E's revocationpubkey.
-- 2. Every vector gives its expected outcome.  The expected key is a policy
--    constant, so each policy is its own program instance: vectors are run in
--    groups that share a policy, each against that instance's CMR.
-- 3. Static cost (identical for every instance: only constants differ).
module Main where
import Control.Monad (forM, forM_, unless)
import Data.List (groupBy)
import qualified Data.List as L
import Data.Ord (comparing)
import Data.Function (on)
import System.Exit (exitFailure)
import System.IO (hFlush, stdout)
import JetDiscovery.Types
import JetDiscovery.Run
import JetDiscovery.Followup.Bolt3Justice

main :: IO ()
main = do
  let dOk = [ refGenerateFromSeed seed i == out | (_, seed, i, out) <- appendixD ]
      (rbBytes, secret, revPub) = appendixE
      eOk = refRevocationPubkey (decompressRef rbBytes) secret == revPub && compress (decompressRef rbBytes) == rbBytes
  say ("Appendix D secrets reproduced: " ++ show (length (filter id dOk)) ++ "/" ++ show (length dOk))
  say ("Appendix E revocationpubkey reproduced: " ++ show eOk)
  unless (and dOk && eOk) exitFailure
  let ident = case entry of Entry i _ _ _ _ _ _ _ -> i
      make = justiceProgram
      vectors = justiceVectors
  do
      let policyOf v = let (rb, ex, _) = vecWitness v in (rb, ex)
          groups = groupBy ((==) `on` policyOf) vectors
      say (ident ++ " policy instances: " ++ show (length groups))
      results <- fmap concat $ forM groups $ \g -> do
        let cmr = progCmr (make (vecWitness (head g)))
        forM (runVectors make cmr g) $ \res -> do
          say (vrName res ++ "\texpected=" ++ show (vrExpect res) ++ "\t" ++ vrNote res ++ "\tpass=" ++ show (vrOk res))
          return (vrOk res)
      say ("vectors: " ++ show (length (filter id results)) ++ "/" ++ show (length results) ++ " pass")
      unless (and results) exitFailure
      let ms = [ measure (make (vecWitness (head g))) | g <- groups ]
          m = L.maximumBy (comparing mCost) ms
      forM_ (zip [1 :: Int ..] ms) $ \(i, mi) -> say ("instance " ++ show i ++ " cost_mwu=" ++ show (mCost mi) ++ " program_bits=" ++ show (mProgBits mi))
      say ("cost identical across instances: " ++ show (all ((== mCost m) . mCost) ms) ++ "; the rest reports the most expensive")
      say ("cost_mwu=" ++ show (mCost m) ++ " primitive_mwu=" ++ show (mCostBase m) ++ " whatif_mwu=" ++ show (mCostWhatIf m))
      say ("program_bits=" ++ show (mProgBits m) ++ " witness_bits=" ++ show (mWitBits m) ++ " dag_nodes=" ++ show (mNodes m))
      say ("budget_max_fraction=" ++ show (fromIntegral (mCost m) / 1000 / fromIntegral budgetMax :: Double))
      forM_ (mCandidateCosts m) $ \(name, (iso, occ, sites)) ->
        unless (sites == 0) $ say ("candidate " ++ name ++ " isolated_mwu=" ++ show iso ++ " occurrences=" ++ show occ ++ " sites=" ++ show sites)
      forM_ (mAblations m) $ \(name, c) -> say ("ablation " ++ name ++ " mwu=" ++ show c)
 where say s = putStrLn s >> hFlush stdout
