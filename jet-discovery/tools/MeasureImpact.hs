{-# LANGUAGE GADTs, RankNTypes #-}
-- Run from jet-discovery. An optional exact id list selects a shard.
module Main where
import Control.Monad (forM_, when)
import Data.List (intercalate)
import qualified Data.Map.Strict as M
import System.Environment (getArgs)
import System.IO
import Simplicity.Term.Core (TyC,witness,(>>>),unit)
import Simplicity.Ty.Word
import Simplicity.Weight (milliWeight)
import JetDiscovery.Corpus (corpus)
import JetDiscovery.Types
import JetDiscovery.Followup.ImpactGraph
import JetDiscovery.Followup.ZkOverlay
import JetDiscovery.Followup.ObservedSimf
import qualified JetDiscovery.Followup.Bip340Batch as Batch
import qualified JetDiscovery.Followup.Bolt3Justice as Bolt
import qualified JetDiscovery.Followup.FalconCore as Falcon
import qualified JetDiscovery.Followup.RsaPss2048 as RSA
import qualified JetDiscovery.Followup.FrostTranscript as Frost
import qualified JetDiscovery.Followup.Bn254Precompiles as BN
import qualified JetDiscovery.Followup.Bn254PrecompilesPlain as Plain
import qualified JetDiscovery.Followup.Bls12381 as BLS
import qualified JetDiscovery.Followup.Bn254Crt as CRT
import JetDiscovery.Followup.ZkField
import JetDiscovery.Followup.GfKernels
import JetDiscovery.Followup.Bech32Kernel
import JetDiscovery.Lib.Bytes (konst)
import qualified Simplicity.Programs.Arith as A
import qualified Simplicity.Term.Core as T
import qualified KernelRoutes as K
import qualified PairGraph as Pair
import qualified JetDiscovery.Followup.Bn254PairingRef as R
import Simplicity.Programs.Generic (eq)
import Simplicity.Programs.Bit (verify)

data Work where
  Work :: (TyC a, TyC b) => String -> Graph a b -> Work
entry (Entry i _ _ _ _ _ make (v:_)) = Work i (unProg (make (vecWitness v)))
entry _ = error "empty vector set"
split sep s = case break (==sep) s of (x,[]) -> [x]; (x,_:xs) -> x:split sep xs
readRows f = map (split '\t') . drop 1 . lines <$> readFile ("reports/data/" ++ f)
hex x = read ("0x"++x) :: Integer
wordsOf s = map hex (split ',' s)
chunks [] = []
chunks (x:y:a:b:c:d:xs) = ((x,y),(a,b,c,d)):chunks xs
chunks _ = error "invalid pairing input"
observed r = Work ("simf/"++repo++"/"++path) $ case decodeBase64 encoded >>= decodeProgram of
  Right d | drop 2 (show (dElementsCmr d)) == cmr -> unProg (portProg d)
  _ -> error ("bad CMR " ++ path)
 where (repo:_:path:_:_:_:cmr:_:_:_:encoded:_) = r

closed :: String -> Graph () () -> Work
closed = Work
sample :: Integer -> R.F12
sample k = ((g 1, g 2, g 3), (g 4, g 5, g 6))
 where g i = ((k * 7919 * i * i + 13 * i + k) `mod` R.p, (k * 104729 * i + 3 * i * i * i + 1) `mod` R.p)

unitTests = [closed ("unit-"++n) t | (n,t) <-
    [ ("f12mul", check Pair.f12mulT (m a, m b) (m (R.f12mul a b)))
    , ("f12sq", check Pair.f12sqT (m a) (m (R.f12sq a)))
    , ("frob", check Pair.frobT (m a) (m (R.frob a)))
    , ("powu", check Pair.powUT (m a) (m (R.f12pow a R.u)))
    , ("finalexp", check (Pair.finalExpT (m (R.f12inv a))) (m a) (m (R.finalExpDirect a))) ]]
 where
  m = Pair.montyF12
  a = sample 1
  b = sample 2
  check :: (TyC x, TyC y) => Graph x y -> x -> y -> Graph () ()
  check op x y = witness (x,y) >>> (((T.oh >>> op) T.&&& T.ih) >>> eq >>> verify)

work = do
  original <- corpus
  batch <- Batch.entry
  (rsa,_) <- RSA.entry
  (key,_) <- RSA.loadWycheproof
  simf <- readRows "observed-simf-programs.tsv"
  bls <- readRows "followup-bls12381-vectors.tsv"
  bn <- readRows "followup-bn254-vectors.tsv"
  pairs <- readRows "followup-bn254-pairing-vectors.tsv"
  let geth = [(n,((x,y),(z,w)),out) | ["g1add",n,ops,o] <- bls, not (null ops),
               let [x,y,z,w] = wordsOf ops, let out = if take 6 o == "ERROR:" then Nothing else let [u,v] = wordsOf o in Just (u,v)]
      ((a,b,c,d,e,f):_) = [(x,y,z,w,u,v) | ["add",_,ops,o] <- bn, let [x,y,z,w]=wordsOf ops, let [u,v]=wordsOf o]
      ((g,h,s,i,j):_) = [(x,y,t,u,v) | ["mul",_,ops,o] <- bn, let [x,y,t]=wordsOf ops, let [u,v]=wordsOf o]
      pairing = [Work ("bn254-pairing-"++show (length raw)) (Pair.pairingT (Pair.pairingHints raw (hex out)))
                | ["pairing",n,ws,out] <- pairs, n `elem` ["empty_data","one_point","jeff1","jeff4","ten_point_match_1"],
                  let raw = if ws=="-" then [] else chunks (wordsOf ws)]
      variants = [Work (entryId p ++ "-" ++ show impl) t | impl <- [Param,Specific],
                   p <- [BLS.fp2MulEntry (BLS.blsFp impl), BLS.millerEntry (BLS.blsFp impl), BLS.g1addEntry (BLS.blsFp impl) geth],
                   Entry _ _ _ _ _ _ make (v:_) <- [p], let t = unProg (make (vecWitness v)) :: Graph () ()]
  pure $ map entry original ++
    [observed r | r <- simf, r !! 5 == "compiled", r !! 7 == ""] ++
    map entry ([batch,rsa,Falcon.entry,Bolt.entry,Frost.entry] ++ BLS.entries geth ++ CRT.entries) ++
    [closed "followup-eip196-bn254-ecadd" (witness (BN.addWitness (a,b) (c,d) (e,f)) >>> BN.ecaddT)
    ,closed "followup-eip196-bn254-ecmul" (witness (BN.mulWitness (g,h) s (i,j)) >>> BN.ecmulT)
    ,closed "plain-ecadd" (witness (Plain.addWitness (a,b) (c,d) (e,f)) >>> Plain.ecaddT)
    ,closed "plain-ecmul" (witness (Plain.mulWitness (1,2) 5 (0,0)) >>> Plain.ecmulT)
    ,Work "bech32_polymod_step" polymodStepT
    ,Work "gf256_mul" gf256MulT,Work "gf256_mul_acc" gf256MulAccT
    ,Work "gf16_mul" gf16MulT,Work "gf16_mul_acc" gf16MulAccT
    ,Work "gf256_mul_table" gf256MulTableT,Work "gf256_mul_acc_table" gf256MulAccTableT
    ,Work "gf16_mul_table" gf16MulTableT,Work "gf16_mul_acc_table" gf16MulAccTableT
    ,closed "rsa-hinted-modmul" (unit >>> konst ((toWord2048 3,toWord2048 5),toWord2048 0) >>> RSA.modmulHintT (RSA.kN key) >>> unit)
    ,Work "vts-modmul-1024" ((T.drop (A.multiply word1024) T.&&& ((unit >>> A.zero word1024) T.&&& T.oh)) >>> A.div_mod word2048 >>> T.ih >>> T.ih)
    ,Work "vts-modmul-2048" ((T.drop (A.multiply word2048) T.&&& ((unit >>> A.zero word2048) T.&&& T.oh)) >>> A.div_mod word4096 >>> T.ih >>> T.ih)
    ] ++ variants ++ pairing ++ [Work ("bare/"++n++"/"++form) t | K.Kernel n form _ t <- K.kernels] ++ unitTests

main = do
  args <- getArgs
  hSetBuffering stdout LineBuffering
  case args of
    ["--fingerprints"] -> forM_ fingerprints $ \(n,h) -> putStrLn (n ++ "\t" ++ drop 2 h)
    ["--prices"] -> forM_ zkCandidateInfo $ \(ZkInfo n c method) ->
      putStrLn (intercalate "\t" [n,show (milliWeight c),method])
    _ -> do
      ws <- work
      forM_ ws $ \(Work n g) ->
        if args == ["--list"] then putStrLn n else when (null args || n `elem` args) $ do
          hPutStrLn stderr n
          let (base,both,rows) = evaluateGraph g
              hits = M.fromList [(k,intercalate "," [show c,show m,show sites]) | (k,c,m,sites) <- rows]
          putStrLn (intercalate "\t" ([n,show base,show both] ++ [M.findWithDefault "-" k hits | k <- names]))
