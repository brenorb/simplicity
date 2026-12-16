-- | Check and measure followup/src/JetDiscovery/Followup/Bech32Kernel.hs.
--
--   ghc -O1 -package-db dist-newstyle/packagedb/ghc-9.8.4 -package jet-discovery \
--       -ifollowup/src tools/Bech32KernelSmoke.hs
--
-- 1. Folding 'polymodStepT' (evaluated with the (->) semantics) over every
--    example invoice in BOLT 11's "Examples" section gives the bech32 constant
--    1, and so does the reference; one changed character makes it differ.
-- 2. Static cost of one step (cost of @witness >>> step >>> unit@ minus
--    @witness >>> unit@), and the character count of each example.
module Main where
import Control.Monad (unless, forM_)
import Data.Char (toLower)
import Data.List (elemIndex, isPrefixOf)
import Data.Maybe (fromJust)
import System.Exit (exitFailure)
import System.IO (hFlush, stdout)
import Simplicity.Term.Core (Core, witness, unit, (>>>))
import Simplicity.Ty.Word
import JetDiscovery.Types
import JetDiscovery.Run
import JetDiscovery.Followup.Bech32Kernel

main :: IO ()
main = do
  ls <- lines <$> readFile "vendor-specs-followup/lightning/11-payment-encoding.md"
  let examples = [ drop 2 l | l <- takeWhile (not . ("# Examples of Invalid" `isPrefixOf`)) (dropWhile (/= "# Examples") ls), "> ln" `isPrefixOf` l ]
      values inv = let (hrp, dat) = splitSep (map toLower inv)
                   in expandHrp hrp ++ map (toInteger . fromJust . (`elemIndex` charset)) dat
      splitSep s = let i = last [ k | (k, c) <- zip [0 ..] s, c == '1' ] in (take i s, drop (i + 1) s)
      termFold vs = fromWord32 (foldl (\c v -> polymodStepT (c, toWord32 v)) (toWord32 1) vs)
      mutate inv = let (a, c:b) = splitAt (length inv - 10) inv in a ++ [if c == 'q' then 'p' else 'q'] ++ b
      ok = [ (termFold (values e) == 1, refPolymod (values e) == 1, termFold (values (mutate e)) /= 1) | e <- examples ]
  say ("BOLT 11 example invoices: " ++ show (length examples))
  say ("term checksum = 1: " ++ show (length (filter (\(a, _, _) -> a) ok)) ++ "; reference = 1: " ++ show (length (filter (\(_, b, _) -> b) ok)) ++ "; one-character change detected: " ++ show (length (filter (\(_, _, c) -> c) ok)))
  unless (all (\(a, b, c) -> a && b && c) ok) exitFailure
  say ("checksum steps per example (expanded prefix + data): min " ++ show (minimum (map (length . values) examples)) ++ ", max " ++ show (maximum (map (length . values) examples)))
  let base = measure (Prog (witness (toWord32 1, toWord32 7) >>> unit))
      one = measure (Prog (witness (toWord32 1, toWord32 7) >>> polymodStepT >>> unit))
  say ("bech32_polymod_step cost_mwu=" ++ show (mCost one - mCost base) ++ " primitive_mwu=" ++ show (mCostBase one - mCostBase base) ++ " dag_nodes=" ++ show (mNodes one))
 where say s = putStrLn s >> hFlush stdout
