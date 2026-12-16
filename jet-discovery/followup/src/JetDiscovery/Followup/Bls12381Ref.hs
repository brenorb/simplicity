-- | Independent Integer reference for BLS12-381: the field tower, the G1 and
-- G2 group laws, the optimal-ate Miller loop, the final exponentiation by
-- (p^12-1)/r, and the EIP-2537 G1ADD (0x0b) and PAIRING (0x0f) semantics.
--
-- Written from the curve definition, not from any implementation. It is
-- checked against published data in tools/Bls12381RefCheck.hs:
--
-- * the generators lie on their curves and have order r;
-- * every go-ethereum EIP-2537 G1ADD and pairing vector is reproduced
--   (vendor-specs-followup/bls12381/, decoded by tools/bls12381_vectors.py);
-- * the pairing is bilinear and non-degenerate on the generators.
--
-- Tower: Fp2 = Fp[u]/(u^2+1), Fp6 = Fp2[v]/(v^3-(1+u)), Fp12 = Fp6[w]/(w^2-v).
-- G2 is on the M-type twist y^2 = x^3 + 4(1+u), untwisted by
-- (x, y) -> (x/w^2, y/w^3).
module JetDiscovery.Followup.Bls12381Ref
  ( pBLS, rBLS, xBLS
  , Fp2, Fp6, Fp12, G1, G2
  , g1Gen, g2Gen
  , fpInv, fpSqrt
  , f2Add, f2Sub, f2Mul, f2Inv, f2Neg, f2Sq
  , f6Mul, f12Mul, f12Sq, f12One, f12Conj, f12Pow
  , g1Add, g1Mul, g1OnCurve, g2Add, g2Mul, g2OnCurve
  , lineDouble, lineAdd, millerDoubleRef, millerLoop, finalExp, pairing, pairingCheck
  , eip2537G1Add, eip2537Pairing, PairInput
  ) where

import Data.Bits (testBit)

pBLS, rBLS, xBLS :: Integer
pBLS = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
rBLS = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
xBLS = -0xd201000000010000

md :: Integer -> Integer
md a = a `mod` pBLS

fpPow :: Integer -> Integer -> Integer
fpPow b e = go (md b) e 1 where
  go _ 0 acc = acc
  go x k acc = go (md (x * x)) (k `div` 2) (if odd k then md (acc * x) else acc)

fpInv :: Integer -> Integer
fpInv a = fpPow a (pBLS - 2)

-- | p = 3 mod 4, so a square root is a^((p+1)/4) when one exists.
fpSqrt :: Integer -> Maybe Integer
fpSqrt a = let s = fpPow a ((pBLS + 1) `div` 4) in if md (s * s) == md a then Just s else Nothing

-- Fp2 ------------------------------------------------------------------------------

type Fp2 = (Integer, Integer)

f2Add, f2Sub, f2Mul :: Fp2 -> Fp2 -> Fp2
f2Add (a, b) (c, d) = (md (a + c), md (b + d))
f2Sub (a, b) (c, d) = (md (a - c), md (b - d))
f2Mul (a, b) (c, d) = (md (a * c - b * d), md (a * d + b * c))

f2Neg, f2Sq, f2Inv, f2MulXi :: Fp2 -> Fp2
f2Neg (a, b) = (md (negate a), md (negate b))
f2Sq x = f2Mul x x
f2Inv (a, b) = let n = fpInv (md (a * a + b * b)) in (md (a * n), md (negate b * n))
-- multiply by xi = 1 + u
f2MulXi (a, b) = (md (a - b), md (a + b))

f2Zero, f2One :: Fp2
f2Zero = (0, 0)
f2One = (1, 0)

f2Scale :: Integer -> Fp2 -> Fp2
f2Scale k (a, b) = (md (k * a), md (k * b))

-- Fp6, Fp12 --------------------------------------------------------------------------

type Fp6 = (Fp2, Fp2, Fp2)
type Fp12 = (Fp6, Fp6)

f6Add, f6Sub, f6Mul :: Fp6 -> Fp6 -> Fp6
f6Add (a0, a1, a2) (b0, b1, b2) = (f2Add a0 b0, f2Add a1 b1, f2Add a2 b2)
f6Sub (a0, a1, a2) (b0, b1, b2) = (f2Sub a0 b0, f2Sub a1 b1, f2Sub a2 b2)
-- schoolbook, reduced with v^3 = xi
f6Mul (a0, a1, a2) (b0, b1, b2) =
  ( f2Add (f2Mul a0 b0) (f2MulXi (f2Add (f2Mul a1 b2) (f2Mul a2 b1)))
  , f2Add (f2Add (f2Mul a0 b1) (f2Mul a1 b0)) (f2MulXi (f2Mul a2 b2))
  , f2Add (f2Add (f2Mul a0 b2) (f2Mul a1 b1)) (f2Mul a2 b0) )

f6MulV :: Fp6 -> Fp6
f6MulV (a0, a1, a2) = (f2MulXi a2, a0, a1)

f6Neg :: Fp6 -> Fp6
f6Neg (a, b, c) = (f2Neg a, f2Neg b, f2Neg c)

f6Zero, f6One :: Fp6
f6Zero = (f2Zero, f2Zero, f2Zero)
f6One = (f2One, f2Zero, f2Zero)

f6Inv :: Fp6 -> Fp6
f6Inv (a0, a1, a2) = (f2Mul c0 t, f2Mul c1 t, f2Mul c2 t)
 where
  c0 = f2Sub (f2Sq a0) (f2MulXi (f2Mul a1 a2))
  c1 = f2Sub (f2MulXi (f2Sq a2)) (f2Mul a0 a1)
  c2 = f2Sub (f2Sq a1) (f2Mul a0 a2)
  t = f2Inv (f2Add (f2Mul a0 c0) (f2MulXi (f2Add (f2Mul a2 c1) (f2Mul a1 c2))))

f12Mul :: Fp12 -> Fp12 -> Fp12
f12Mul (a0, a1) (b0, b1) = (f6Add (f6Mul a0 b0) (f6MulV (f6Mul a1 b1)), f6Add (f6Mul a0 b1) (f6Mul a1 b0))

f12Sq :: Fp12 -> Fp12
f12Sq a = f12Mul a a

f12One :: Fp12
f12One = (f6One, f6Zero)

-- | Conjugation: the p^6 Frobenius, w -> -w.
f12Conj :: Fp12 -> Fp12
f12Conj (a, b) = (a, f6Neg b)

f12Inv :: Fp12 -> Fp12
f12Inv (a, b) = (f6Mul a t, f6Neg (f6Mul b t))
 where t = f6Inv (f6Sub (f6Mul a a) (f6MulV (f6Mul b b)))

f12Pow :: Fp12 -> Integer -> Fp12
f12Pow b e
  | e < 0 = f12Pow (f12Inv b) (negate e)
  | otherwise = go b e f12One
 where
  go _ 0 acc = acc
  go x k acc = go (f12Sq x) (k `div` 2) (if odd k then f12Mul acc x else acc)

-- Groups ---------------------------------------------------------------------------

type G1 = Maybe (Integer, Integer)
type G2 = Maybe (Fp2, Fp2)

g1Gen :: (Integer, Integer)
g1Gen = ( 0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb
        , 0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1 )

g2Gen :: (Fp2, Fp2)
g2Gen = ( ( 0x024aa2b2f08f0a91260805272dc51051c6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8
          , 0x13e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e )
        , ( 0x0ce5d527727d6e118cc9cdc6da2e351aadfd9baa8cbdd3a76d429a695160d12c923ac9cc3baca289e193548608b82801
          , 0x0606c4a02ea734cc32acd2b02bc28b99cb3e287e85a763af267492ab572e99ab3f370d275cec1da1aaa9075ff05f79be ) )

g1OnCurve :: (Integer, Integer) -> Bool
g1OnCurve (x, y) = md (y * y - x * x * x - 4) == 0

g2OnCurve :: (Fp2, Fp2) -> Bool
g2OnCurve (x, y) = f2Sq y == f2Add (f2Mul (f2Sq x) x) (4, 4)

g1Add :: G1 -> G1 -> G1
g1Add Nothing q = q
g1Add q Nothing = q
g1Add (Just (x1, y1)) (Just (x2, y2))
  | x1 == x2 && md (y1 + y2) == 0 = Nothing
  | otherwise = Just (x3, md (l * (x1 - x3) - y1))
 where
  l | x1 == x2 = md (3 * x1 * x1 * fpInv (2 * y1))
    | otherwise = md ((y2 - y1) * fpInv (x2 - x1))
  x3 = md (l * l - x1 - x2)

g2Add :: G2 -> G2 -> G2
g2Add Nothing q = q
g2Add q Nothing = q
g2Add (Just (x1, y1)) (Just (x2, y2))
  | x1 == x2 && f2Add y1 y2 == f2Zero = Nothing
  | otherwise = Just (x3, f2Sub (f2Mul l (f2Sub x1 x3)) y1)
 where
  l | x1 == x2 = f2Mul (f2Scale 3 (f2Sq x1)) (f2Inv (f2Scale 2 y1))
    | otherwise = f2Mul (f2Sub y2 y1) (f2Inv (f2Sub x2 x1))
  x3 = f2Sub (f2Sq l) (f2Add x1 x2)

mulWith :: (Maybe a -> Maybe a -> Maybe a) -> Maybe a -> Integer -> Maybe a
mulWith add q k = foldl step Nothing [bits, bits - 1 .. 0]
 where
  bits = max 0 (integerLog2 k)
  step acc i = let d = add acc acc in if k > 0 && testBit k i then add d q else d
  integerLog2 n = length (takeWhile (> 1) (iterate (`div` 2) n))

g1Mul :: G1 -> Integer -> G1
g1Mul = mulWith g1Add

g2Mul :: G2 -> Integer -> G2
g2Mul = mulWith g2Add

-- Miller loop ------------------------------------------------------------------------

-- | A line through twist points, scaled by w^3 (a factor in a proper
-- subfield, killed by the final exponentiation), evaluated at P = (xp, yp):
-- (lambda X - Y) + (-lambda xp) v + yp v w, for slope lambda and point (X, Y).
lineAt :: Fp2 -> (Fp2, Fp2) -> (Integer, Integer) -> Fp12
lineAt l (x, y) (xp, yp) = ((f2Sub (f2Mul l x) y, f2Neg (f2Scale xp l), f2Zero), (f2Zero, (md yp, 0), f2Zero))

-- | Doubling: slope, tangent line at P, and 2T.
lineDouble :: (Fp2, Fp2) -> (Integer, Integer) -> (Fp2, Fp12, (Fp2, Fp2))
lineDouble t@(x, y) p = (l, lineAt l t p, (x3, f2Sub (f2Mul l (f2Sub x x3)) y))
 where
  l = f2Mul (f2Scale 3 (f2Sq x)) (f2Inv (f2Scale 2 y))
  x3 = f2Sub (f2Sq l) (f2Scale 2 x)

-- | Addition of T and Q (T /= +-Q): slope, chord at P, and T + Q.
lineAdd :: (Fp2, Fp2) -> (Fp2, Fp2) -> (Integer, Integer) -> (Fp2, Fp12, (Fp2, Fp2))
lineAdd t@(x1, y1) (x2, y2) p = (l, lineAt l t p, (x3, f2Sub (f2Mul l (f2Sub x1 x3)) y1))
 where
  l = f2Mul (f2Sub y2 y1) (f2Inv (f2Sub x2 x1))
  x3 = f2Sub (f2Sq l) (f2Add x1 x2)

-- | One doubling step of the Miller loop: f' = f^2 * l_{T,T}(P), T' = 2T.
-- Returns (f', T', slope); the slope is the witness hint of the kernel.
millerDoubleRef :: Fp12 -> (Fp2, Fp2) -> (Integer, Integer) -> (Fp12, (Fp2, Fp2), Fp2)
millerDoubleRef f t p = let (l, ln, t') = lineDouble t p in (f12Mul (f12Sq f) ln, t', l)

-- | f_{|x|,Q}(P), conjugated because x < 0.
millerLoop :: (Integer, Integer) -> (Fp2, Fp2) -> Fp12
millerLoop p q = f12Conj (fst (foldl step (f12One, q) bitsDown))
 where
  ax = abs xBLS
  top = length (takeWhile (> 1) (iterate (`div` 2) ax))
  bitsDown = [top - 1, top - 2 .. 0]
  step (f, t) i =
    let (f', t', _) = millerDoubleRef f t p
    in if testBit ax i then let (_, ln, t'') = lineAdd t' q p in (f12Mul f' ln, t'') else (f', t')

finalExp :: Fp12 -> Fp12
finalExp f = f12Pow f ((pBLS ^ (12 :: Int) - 1) `div` rBLS)

pairing :: (Integer, Integer) -> (Fp2, Fp2) -> Fp12
pairing p q = finalExp (millerLoop p q)

-- | Product of pairings equals one; infinity factors contribute one.
pairingCheck :: [(G1, G2)] -> Bool
pairingCheck pairs = finalExp (foldl f12Mul f12One [ millerLoop p q | (Just p, Just q) <- pairs ]) == f12One

-- EIP-2537 ---------------------------------------------------------------------------

-- | Decode one 64-byte field word: top 16 bytes zero and value below p.
decodeFp :: Integer -> Maybe Integer
decodeFp w | w >= 2 ^ (384 :: Int) || w >= pBLS = Nothing
           | otherwise = Just w

decodeG1 :: (Integer, Integer) -> Maybe G1
decodeG1 (xw, yw) = do
  x <- decodeFp xw
  y <- decodeFp yw
  if x == 0 && y == 0 then Just Nothing
  else if g1OnCurve (x, y) then Just (Just (x, y)) else Nothing

-- | G1ADD: no subgroup check; Nothing = the call fails.
eip2537G1Add :: (Integer, Integer) -> (Integer, Integer) -> Maybe (Integer, Integer)
eip2537G1Add a b = maybe (0, 0) id <$> (g1Add <$> decodeG1 a <*> decodeG1 b)

-- | (G1 (x, y), G2 ((x0, x1), (y0, y1))) as raw 64-byte words.
type PairInput = ((Integer, Integer), ((Integer, Integer), (Integer, Integer)))

-- | PAIRING: both points on their curves and in the order-r subgroup.
eip2537Pairing :: [PairInput] -> Maybe Bool
eip2537Pairing ins = pairingCheck <$> mapM decodePair ins
 where
  decodePair (g1, ((x0, x1), (y0, y1))) = do
    p <- decodeG1 g1
    xs <- mapM decodeFp [x0, x1, y0, y1]
    let [a0, a1, b0, b1] = xs
        q | all (== 0) xs = Just Nothing
          | g2OnCurve ((a0, a1), (b0, b1)) = Just (Just ((a0, a1), (b0, b1)))
          | otherwise = Nothing
    q' <- q
    if g1Mul p rBLS == Nothing && g2Mul q' rBLS == Nothing then Just (p, q') else Nothing
