{-# LANGUAGE RankNTypes, GADTs #-}
-- | Price the zero-knowledge field kernels on every route
-- (followup/src/JetDiscovery/Followup/ZkOverlay.hs) on the corpus cost model.
--
--   ghc -O1 -rtsopts -package-db dist-newstyle/packagedb/ghc-9.8.4 -package jet-discovery \
--       -ifollowup/src -outputdir dist-newstyle/followup-build-routes -o dist-newstyle/followup-build/zk-routes \
--       tools/ZkRoutes.hs
--
-- Run from jet-discovery/: zk-routes [--routes R1,R2,...] [KERNEL-PREFIX ...] > reports/data/followup-zk-routes.tsv
--
-- With --routes, every kernel form is priced on exactly the listed routes
-- (used for reports/data/followup-zk-routes-proposal.tsv).
--
-- Each row is the static cost bound of a bare typed arrow (no witness,
-- canonical checks or equality wrapper) with every existing Bitcoin jet plus
-- the route's candidates, and the candidates' multiplicities on the worst
-- path. Native ("existing") rows are measurements; candidate rows are
-- ESTIMATEs because the candidate prices are.
module Main where
import Control.Monad (forM_, when)
import Data.List (intercalate, isPrefixOf)
import System.Environment (getArgs)
import System.IO (hFlush, stdout)
import qualified Simplicity.Bitcoin.Term as Term
import Simplicity.Ty (TyC)
import Simplicity.Ty.Word (Word256, Word512)
import JetDiscovery.Followup.ZkField
import JetDiscovery.Followup.ZkOverlay
import JetDiscovery.Followup.Bls12381 (blsFp, blsFr, millerDoubleT, g1addT, MillerIn, MillerOut, G2A)
import JetDiscovery.Followup.Bn254Crt (bn254Fp, crtMul)
import qualified JetDiscovery.Corpus.BN254 as BN254

data Kernel where
  Kernel :: (TyC a, TyC b) => String -> String -> [String] -> (forall term. (Term.Simplicity term, Term.Primitive term) => term a b) -> Kernel

fieldKernels :: (TyC w) => String -> (Impl -> PF w) -> [String] -> [String] -> [String] -> [Kernel]
fieldKernels tag mk montRoutes paramRoutes specRoutes =
  [ Kernel (tag ++ "-mul") "montgomery" ("existing" : montRoutes) (fmul (mk Mont))
  , Kernel (tag ++ "-mul") "param" ("existing" : paramRoutes) (fmul (mk Param))
  , Kernel (tag ++ "-mul") "specific" ("existing" : specRoutes) (fmul (mk Specific))
  , Kernel (tag ++ "-add") "canonical" ("existing" : montRoutes ++ paramRoutes) (fadd (mk Mont))
  , Kernel (tag ++ "-sub") "canonical" ("existing" : montRoutes ++ paramRoutes) (fsub (mk Mont))
  ]

-- | A bigger kernel in all three forms.
threeForms :: (TyC a, TyC b) => String -> [String] -> [String] -> [String]
           -> (Impl -> (forall term. (Term.Simplicity term, Term.Primitive term) => term a b)) -> [Kernel]
threeForms name montRoutes paramRoutes specRoutes k =
  [ Kernel name "montgomery" ("existing" : montRoutes) (k Mont)
  , Kernel name "param" paramRoutes (k Param)
  , Kernel name "specific" specRoutes (k Specific) ]

kernels :: [Kernel]
kernels =
  fieldKernels "bn254-fp" bn254Fp ["u256-mul", "u256"] ["modmul-256", "modmul-256+addsub"] ["bn254-fp", "bn254-fp+addsub"]
  ++ [ Kernel "bn254-fp-mul" "crt" ["existing"] crtMul
     , Kernel "bn254-fp-mul" "frozen-plain" ["existing", "u256-mul", "u256-div", "bn254-fp"] BN254.fpMul ]
  ++ fieldKernels "bls-fr" blsFr ["u256-mul", "u256"] ["modmul-256", "modmul-256+addsub"] ["bls-fr", "bls-fr+addsub"]
  ++ fieldKernels "bls-fp" blsFp ["u512-mul", "u512"] ["modmul-512", "modmul-512+addsub"] ["bls-fp", "bls-fp+addsub"]
  ++ threeForms "bls-fp2-mul" ["u512-mul", "u512"] ["modmul-512", "modmul-512+addsub"] ["bls-fp", "bls-fp+addsub"]
       (\i -> f2mul (blsFp i) :: forall term. (Term.Simplicity term, Term.Primitive term) => term (F2 Word512, F2 Word512) (F2 Word512))
  ++ threeForms "bls-miller-double-step" ["u512-mul", "u512"] ["modmul-512", "modmul-512+addsub"] ["bls-fp", "bls-fp+addsub"]
       (\i -> millerDoubleT (blsFp i) :: forall term. (Term.Simplicity term, Term.Primitive term) => term (MillerIn Word512) (MillerOut Word512))
  ++ threeForms "bls-g1add-eip2537" ["u512-mul", "u512"] ["modmul-512", "modmul-512+addsub"] ["bls-fp", "bls-fp+addsub"]
       (\i -> g1addT (blsFp i) :: forall term. (Term.Simplicity term, Term.Primitive term) => term (((Word512, Word512), (Word512, Word512)), ((Word512, Word512), Word512)) ())

main :: IO ()
main = do
  args <- getArgs
  let (override, prefixes) = case args of
        ("--routes" : rs : rest) -> (Just (words (map (\c -> if c == ',' then ' ' else c) rs)), rest)
        _ -> (Nothing, args)
  putStrLn (intercalate "\t" ["kernel", "form", "route", "route_candidates", "mwu", "candidate_occurrences"])
  forM_ kernels $ \(Kernel name form routes t) ->
    when (null prefixes || any (`isPrefixOf` name) prefixes) $
      forM_ (maybe routes id override) $ \r -> do
        let (c, occ) = routeCostOcc r t
        putStrLn (intercalate "\t" [name, form, r, intercalate "," (routeMembers r), show c, intercalate "," [ n ++ "=" ++ show m | (n, m) <- occ ]])
        hFlush stdout
