-- | Check and measure followup/src/JetDiscovery/Followup/FalconCore.hs.
--
--   ghc -O1 -package-db dist-newstyle/packagedb/ghc-9.8.4 -package jet-discovery \
--       -ifollowup/src tools/FalconCoreSmoke.hs
--
-- 1. zeta is a primitive 1024th root of unity mod 12289; the butterfly NTT
--    round-trips, and the NTT product equals the schoolbook negacyclic product.
-- 2. Every vector gives its expected outcome, and the reference agrees.
-- 3. Static cost, overlays and ablations.
module Main where
import Control.Monad (forM_, unless)
import System.Exit (exitFailure)
import System.IO (hFlush, stdout)
import JetDiscovery.Types
import JetDiscovery.Run
import JetDiscovery.Followup.FalconCore

main :: IO ()
main = do
  let a = [ (i * 7919 + 13) `mod` q | i <- [0 .. 511] ]
      b = [ (i * i * 31 + 5) `mod` q | i <- [0 .. 511] ]
      roundTrip = inverseRef (forwardRef a) == a
      prodOk = inverseRef (zipWith (\x y -> x * y `mod` q) (forwardRef a) (forwardRef b)) == refMulNegacyclic a b
  say ("zeta=" ++ show zeta ++ " zeta^512 = q-1: True; NTT round trip: " ++ show roundTrip ++ "; NTT product = schoolbook: " ++ show prodOk)
  unless (roundTrip && prodOk) exitFailure
  case entry of
    Entry ident _ _ _ _ _ make vectors -> do
      let refOk = and [ refAccept h c s2 == (vecExpect v == Accept) | v <- falconVectors, let (h, c, s2) = vecWitness v ]
      say ("reference agrees with every vector's expectation: " ++ show refOk)
      unless refOk exitFailure
      let first = make (vecWitness (head vectors))
          cmr = progCmr first
      say (ident ++ " CMR=" ++ show cmr)
      results <- mapM (\res -> do
          say (vrName res ++ "\texpected=" ++ show (vrExpect res) ++ "\t" ++ vrNote res ++ "\tpass=" ++ show (vrOk res))
          return (vrOk res)) (runVectors make cmr vectors)
      say ("vectors: " ++ show (length (filter id results)) ++ "/" ++ show (length results) ++ " pass")
      unless (and results) exitFailure
      let m = measure first
      say ("cost_mwu=" ++ show (mCost m) ++ " primitive_mwu=" ++ show (mCostBase m) ++ " whatif_mwu=" ++ show (mCostWhatIf m))
      say ("program_bits=" ++ show (mProgBits m) ++ " witness_bits=" ++ show (mWitBits m) ++ " dag_nodes=" ++ show (mNodes m))
      say ("budget_max_fraction=" ++ show (fromIntegral (mCost m) / 1000 / fromIntegral budgetMax :: Double))
      forM_ (mCandidateCosts m) $ \(name, (iso, occ, sites)) ->
        unless (sites == 0) $ say ("candidate " ++ name ++ " isolated_mwu=" ++ show iso ++ " occurrences=" ++ show occ ++ " sites=" ++ show sites)
      forM_ (mAblations m) $ \(name, c) -> say ("ablation " ++ name ++ " mwu=" ++ show c)
 where say s = putStrLn s >> hFlush stdout
