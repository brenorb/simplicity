# How assumptions change the ranking

[Ranking](../RANKING-IMPACT-ONLY.md) · [Scores for all scenarios](../data/impact/sensitivity.tsv)

Each column changes one assumption. A dash indicates zero savings. The [method](../METHOD.md#sensitivity) defines each scenario.

| Family | Main | Original | No pairing | Ten pairs | One P-256 | No ports | Native | Flat | Largest delta | C prices |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `full_add_256` | 1 | 2 | 2 | 1 | 1 | 1 | 1 | 2 | 1 | 1 |
| `full_subtract_256` | 2 | 3 | 3 | 4 | 2 | 2 | 2 | 3 | 2 | 2 |
| `p256_fe_multiply` | 3 | 1 | 1 | 5 | 3 | 3 | 3 | 1 | 3 | 3 |
| `multiply_256` | 4 | 4 | 5 | 2 | 4 | 4 | 4 | 4 | 5 | 4 |
| `full_multiply_256` | 5 | 5 | 4 | 3 | 5 | 5 | 5 | 5 | 6 | 5 |
| `ed25519_fe_multiply` | 6 | 6 | 6 | 7 | 6 | 6 | 6 | 6 | 9 | 6 |
| `full_add_512` | 7 | 19 | 16 | 6 | 7 | 7 | 7 | 7 | 8 | 7 |
| `div_mod_512` | 8 | 13 | 7 | 8 | 9 | 8 | 18 | 10 | 4 | 8 |
| `keccak_f1600` | 9 | 7 | 8 | 9 | 8 | 9 | 9 | 11 | 10 | 9 |
| `qm31_mul` | 10 | 8 | 9 | 10 | 10 | 10 | 8 | 8 | 11 | 10 |
| `bn254_fp_multiply` | 11 | 23 | 10 | 11 | 11 | 11 | — | 9 | 7 | 11 |
| `m31_mul` | 12 | 9 | 11 | 12 | 12 | 12 | 10 | 12 | 14 | 12 |
| `div_mod_256` | 13 | 10 | 12 | 13 | 13 | 13 | 11 | 13 | 16 | 13 |
| `ecrecover` | 14 | 11 | 13 | 14 | 14 | 14 | 12 | 14 | 20 | 14 |
| `sha256_wots_chain_16` | 15 | 12 | 14 | 15 | 15 | 15 | 13 | 15 | 21 | 15 |
| `full_multiply_512` | 16 | — | 15 | 16 | 16 | 16 | 14 | 16 | 22 | 16 |
| `multiply_128` | 17 | 14 | 17 | 17 | 17 | 17 | 15 | 17 | 19 | 17 |
| `mod_multiply_512` | 18 | — | 18 | 18 | 18 | 18 | — | 19 | 12 | 18 |
| `sha512_compress` | 19 | 15 | 19 | 19 | 19 | 19 | 16 | 20 | 24 | 19 |
| `lt_256` | 20 | 16 | 20 | 20 | 20 | 20 | 17 | 21 | 18 | 20 |
| `div_mod_1024` | 21 | — | 21 | 21 | 21 | 21 | — | 22 | 13 | 21 |
| `bls12_381_fp_multiply` | 22 | — | 22 | 22 | 22 | 22 | — | 18 | 17 | 22 |
| `sha256_pair` | 23 | 17 | 23 | 23 | 23 | 23 | 19 | 23 | 25 | 23 |
| `full_subtract_512` | 24 | 21 | 24 | 24 | 24 | 24 | 22 | 25 | 15 | 24 |
| `blake3_compress_cv` | 25 | 18 | 25 | 25 | 25 | 25 | — | 24 | 26 | 25 |
| `ripemd160_compress` | 26 | 20 | 26 | 26 | 26 | 26 | 20 | 26 | 27 | 26 |
| `mod_add_512` | 27 | — | 27 | 27 | 27 | 27 | — | 27 | 28 | 27 |
| `mod_subtract_512` | 28 | — | 28 | 28 | 28 | 28 | — | 28 | 29 | 28 |
| `lt_512` | 29 | 22 | 29 | 29 | 29 | 29 | 23 | 29 | 23 | 29 |
| `signature_unpack` | 30 | 28 | 30 | 30 | 30 | 30 | 21 | 30 | 30 | 30 |
| `blake2b_compress` | 31 | 24 | 31 | 31 | 31 | 31 | — | 32 | 32 | 31 |
| `koalabear_add` | 32 | 25 | 32 | 32 | 32 | 32 | — | 31 | 33 | 32 |
| `blake2s_compress` | 33 | 26 | 33 | 33 | 33 | 33 | — | 33 | 34 | 33 |
| `secp256k1_ecdsa_verify` | 34 | 27 | 34 | 34 | 34 | 34 | 24 | 34 | 36 | 34 |
| `pubkey_unpack_neg` | 35 | 29 | 35 | 35 | 35 | 35 | 25 | 35 | 37 | 35 |
| `mod_multiply_256` | 36 | — | 36 | 36 | 36 | 36 | — | 36 | 31 | 36 |
| `bls12_381_fr_multiply` | 37 | — | 37 | 37 | 37 | 37 | — | 37 | 35 | 37 |
| `mod_add_256` | 38 | — | 38 | 38 | 38 | 38 | — | 38 | 38 | 38 |
| `mod_subtract_256` | 39 | — | 39 | 39 | 39 | 39 | — | 39 | 39 | 39 |

## BN254 pairing size

Each size is an independently measured program. The combined overlay crosses the study's 4,000,050 WU execution ceiling between one and two pairs. Transaction feasibility also depends on witness and serialization constraints.

| Pairs | Existing WU | Add 256 alone | Multiply 256 alone | Combined WU | Combined under ceiling |
| --- | --- | --- | --- | --- | --- |
| 0 | 7.534 | 7.534 | 7.534 | 7.534 | yes |
| 1 | 17,915,640.822 | 10,776,026.262 | 11,384,511.030 | 2,851,432.330 | yes |
| 2 | 27,067,892.156 | 16,522,286.456 | 16,857,400.544 | 4,238,831.640 | no |
| 3 | 36,220,143.490 | 22,268,546.650 | 22,330,290.058 | 5,626,230.950 | no |
| 10 | 100,285,902.828 | 62,492,368.008 | 60,640,516.656 | 15,338,026.120 | no |

## Fixed-stack crossings

33 individual candidate results bring 25 distinct programs within budget. The same program can benefit from several alternatives.

| Group | Candidate | Existing WU | Isolated WU | Budget WU |
| --- | --- | --- | --- | --- |
| followup-eip196-bn254-ecadd | bn254_fp_multiply | 9,330.693 | 834.039 | 1554 |
| eprint-bn254-fp2-multiply | bn254_fp_multiply | 11,821.680 | 415.929 | 4850 |
| xchain-ecrecover | ecrecover | 6,147.718 | 110.871 | 3734 |
| stark-m31-inv | m31_mul | 697.571 | 83.728 | 319 |
| stark-fibonacci-full | qm31_mul | 1,497,462.342 | 281,743.926 | 286745 |
| app-vaa-bridge-replay-payout | keccak_f1600 | 136,523.527 | 9,996.995 | 12721 |
| app-fairswap-file-sale | keccak_f1600 | 93,362.551 | 1,343.255 | 4206 |
| app-compressed-asset-transfer | keccak_f1600 | 48,300.329 | 2,290.681 | 6396 |
| app-permit2-bitmap-transfer | keccak_f1600 | 37,217.352 | 2,710.116 | 10154 |
| app-ocr-report-state-machine | keccak_f1600 | 31,208.149 | 2,452.119 | 8566 |
| xchain-eip712-permit | keccak_f1600 | 24,042.559 | 1,037.735 | 6170 |
| xchain-keccak-merkle-membership | keccak_f1600 | 23,783.769 | 778.945 | 3458 |
| app-sealed-bid-auction-escrow | keccak_f1600 | 6,910.538 | 1,159.332 | 6531 |
| crypto-shake256-xof | keccak_f1600 | 48,583.398 | 19,827.368 | 35673 |
| xchain-ecrecover | keccak_f1600 | 6,147.718 | 396.512 | 3734 |
| xchain-keccak256 | keccak_f1600 | 5,775.502 | 24.296 | 2283 |
| xchain-blake2-compression | blake2s_compress | 3,256.768 | 4.330 | 1976 |
| xchain-blake2-compression | blake2b_compress | 4,641.718 | 11.381 | 2171 |
| pq-shrincs-stateless | sha256_wots_chain_16_fixed | 275,877.127 | 26,588.157 | 29787 |
| app-concentrated-pool-swap | div_mod_256 | 22,235.642 | 9,705.212 | 12694 |
| app-lmsr-prediction-market | div_mod_256 | 17,404.636 | 16,082.358 | 16379 |
| app-lmsr-prediction-market | multiply_128 | 17,404.636 | 16,175.716 | 16379 |
| eprint-bn254-fp2-multiply | div_mod_512 | 11,821.680 | 666.780 | 4850 |
| app-bip32-public-hd-withdrawal | sha512_compress | 22,481.299 | 735.823 | 5611 |
| xchain-sha512 | sha512_compress | 5,454.166 | 17.797 | 3990 |
| crypto-poseidon2-koalabear16 | koalabear_add | 10,947.177 | 4,564.185 | 6723 |
| eprint-ring-sig | full_add_256 | 1,246.504 | 1,003.924 | 1111 |
| eprint-ring-sig | full_subtract_256 | 1,246.504 | 920.828 | 1111 |
| eprint-blind-schnorr-response | full_subtract_256 | 1,189.997 | 964.529 | 982 |
| eprint-ring-sig | lt_256 | 1,246.504 | 891.006 | 1111 |
| eprint-blind-schnorr-response | lt_256 | 1,189.997 | 943.883 | 982 |
| followup-bls12381-fp2-multiply | mod_multiply_512 | 4,487.592 | 974.001 | 1430 |
| followup-bls12381-fp2-multiply | bls12_381_fp_multiply | 4,487.592 | 956.736 | 1430 |
