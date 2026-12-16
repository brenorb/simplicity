-- | Measure every distinct compiled program in reports/data/observed-simf-programs.tsv.
--
--   ghc -O1 -package-db dist-newstyle/packagedb/ghc-9.8.4 -package jet-discovery \
--       -ifollowup/src tools/ObservedSimfMeasure.hs
--   ./ObservedSimfMeasure reports/data/observed-simf-programs.tsv > reports/data/observed-simf-measure.tsv
--
-- For each canonical row (status compiled, no dup_of):
-- * decode with the Elements decoder and check the CMR equals simc's;
-- * Elements static cost (Elements jet costs);
-- * port to Bitcoin (core jets unchanged, same-name same-type transaction jets,
--   witness stand-ins for Elements-only jets) and run the corpus measurement:
--   Bitcoin static cost, primitive-only cost, candidate overlays, ablations;
-- * cost split: jets by name, and the heaviest non-jet sub-DAGs.
module Main where
import Control.Monad (forM_, when)
import Data.List (sortBy, intercalate, isInfixOf)
import qualified Data.Map.Strict as Map
import Data.Ord (comparing, Down(..))
import System.Environment (getArgs)
import System.IO (hFlush, stdout, hPutStrLn, stderr)
import Numeric (showFFloat)
import JetDiscovery.Run
import JetDiscovery.Profile (NodeInfo(..), prettyTy)
import JetDiscovery.Tx (hex, hashToBytes)
import JetDiscovery.Followup.ObservedSimf

splitTab :: String -> [String]
splitTab s = case break (== '\t') s of
  (a, []) -> [a]
  (a, _:r) -> a : splitTab r

wu :: Integer -> String
wu m = showFFloat (Just 3) (fromInteger m / 1000 :: Double) ""

main :: IO ()
main = do
  args <- getArgs
  let (file, only) = case args of
        [f] -> (f, const True)
        (f:pats) -> (f, \p -> any (`isInfixOf` p) pats)
        [] -> error "usage: ObservedSimfMeasure TSV [path-substring ...]"
  ls <- lines <$> readFile file
  let hdr = splitTab (head ls)
      rows = [ Map.fromList (zip hdr (splitTab l)) | l <- tail ls ]
      canon = [ r | r <- rows, r Map.! "status" == "compiled", r Map.! "dup_of" == "", only (r Map.! "path") ]
  putStrLn (intercalate "\t" ["repo","path","cmr_ok","elements_mwu","bitcoin_mwu","budget_max_share","standins","shared_tx_jets","core_jets","jet_mwu","combinator_mwu","top_jets","top_subdags","candidates","ablations","program_bits","witness_bits"])
  forM_ canon $ \r -> do
    let name = r Map.! "repo" ++ "/" ++ r Map.! "path"
    hPutStrLn stderr ("measuring " ++ name)
    case decodeBase64 (r Map.! "program_b64") >>= decodeProgram of
      Left e -> putStrLn (intercalate "\t" [r Map.! "repo", r Map.! "path", "DECODE_ERROR " ++ e])
      Right d -> do
        let cmrOk = drop 2 (show (dElementsCmr d)) == r Map.! "cmr"
            m = measure (portProg d)
            prof = mProfile m
            jetRows = Map.fromListWith (+) [ (drop 4 (niKind ni), niMult ni * niSelf ni) | ni <- prof, take 4 (niKind ni) == "jet:" ]
            jetTotal = sum (Map.elems jetRows)
            count k = sum [ n | ((_, u), n) <- Map.toList (dJets d), u == k ]
            names k = intercalate "," [ j ++ "x" ++ show n | ((j, u), n) <- Map.toList (dJets d), u == k ]
            topJets = take 6 (sortBy (comparing (Down . snd)) (Map.toList jetRows))
            -- Heaviest non-jet sub-DAGs below the root, by inclusive cost (multiplicity x bound).
            subs = take 5 (sortBy (comparing (Down . (\ni -> niMult ni * niTotal ni)))
                     [ ni | ni <- prof, take 4 (niKind ni) /= "jet:", niMult ni * niTotal ni < mCost m, niMult ni * niTotal ni * 20 >= mCost m ])
        putStrLn $ intercalate "\t"
          [ r Map.! "repo", r Map.! "path", show cmrOk ++ (if dFailStandIns d > 0 then "/fail_standins=" ++ show (dFailStandIns d) else if dTypedCmr d == dElementsCmr d then "" else "/TYPED_CMR_DIFFERS")
          , show (dElementsCostMilli d), show (mCost m)
          , showFFloat (Just 6) (fromInteger (mCost m) / 1000 / fromInteger budgetMax :: Double) ""
          , show (count StandIn) ++ (if count StandIn > 0 then ":" ++ names StandIn else "")
          , names Shared
          , show (count Core)
          , show jetTotal, show (mCost m - jetTotal)
          , intercalate ";" [ j ++ "=" ++ wu c | (j, c) <- topJets ]
          , intercalate ";" [ niKind ni ++ "[" ++ prettyTy (niSrc ni) ++ "->" ++ prettyTy (niTgt ni) ++ "]x" ++ show (niMult ni) ++ "=" ++ wu (niMult ni * niTotal ni) ++ "@" ++ take 16 (hex (hashToBytes (niCmr ni))) | ni <- subs ]
          , intercalate ";" [ n ++ "=" ++ wu iso ++ "/occ" ++ show occ | (n, (iso, occ, sites)) <- mCandidateCosts m, sites /= 0 ]
          , intercalate ";" [ n ++ "=" ++ wu c | (n, c) <- mAblations m ]
          , show (mProgBits m), show (mWitBits m)
          ]
        when (not cmrOk) $ hPutStrLn stderr ("CMR MISMATCH " ++ name)
        hFlush stdout
