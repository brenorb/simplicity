-- | Decode one simc-compiled program and print its Elements CMR/cost and Bitcoin port measurement.
--   ghc -O1 -package-db dist-newstyle/packagedb/ghc-9.8.4 -package jet-discovery -ifollowup/src tools/ObservedSimfProbe.hs
module Main where
import qualified Data.Map.Strict as Map
import System.Environment (getArgs)
import JetDiscovery.Run
import JetDiscovery.Followup.ObservedSimf

main :: IO ()
main = do
  [b64] <- getArgs
  let Right bytes = decodeBase64 b64
  case decodeProgram bytes of
    Left e -> putStrLn ("ERROR " ++ e)
    Right d -> do
      putStrLn ("elements_cmr=" ++ show (dElementsCmr d))
      putStrLn ("elements_cost_mwu=" ++ show (dElementsCostMilli d) ++ " nodes=" ++ show (dNodes d))
      mapM_ print (Map.toList (dJets d))
      let m = measure (portProg d)
      putStrLn ("bitcoin_cmr=" ++ show (mCmr m) ++ " cost_mwu=" ++ show (mCost m) ++ " primitive_mwu=" ++ show (mCostBase m) ++ " whatif_mwu=" ++ show (mCostWhatIf m))
      mapM_ print [ c | c@(_, (_, _, sites)) <- mCandidateCosts m, sites /= 0 ]
