# Simplicity jet candidates

Across 39 candidate families, **88 of 253 programs** could cost less and **25** could come within their estimated budgets.

The study covers computations from 16 of 24 [open soft-fork BIPs](BIP-INVENTORY.md), both SHRINCS verification paths, a [Fibonacci STARK verifier](FIBONACCI-STARK.md) and examples drawn from [ePrint](eprint-scan.md) and [Ethereum and Solana contracts](contract-inventory.md).

## Top 16

The [impact score](METHOD.md#impact-score) drops 69% after #16. The shortlist covers 75 distinct programs, including 20 that could move within budget.

| Rank | Candidate family | Programs benefiting / 253 | Average WU saved | Median WU saved |
| --- | --- | --- | --- | --- |
| 1 | `full_add_256` | 62 | 326,438 | 280 |
| 2 | `full_subtract_256` | 54 | 284,421 | 251 |
| 3 | `p256_fe_multiply` | 2 | 9,233,451 | 9,233,451 |
| 4 | `multiply_256` | 15 | 708,960 | 6,068 |
| 5 | `full_multiply_256` | 21 | 503,950 | 9,619 |
| 6 | `ed25519_fe_multiply` | 1 | 2,358,810 | 2,358,810 |
| 7 | `full_add_512` | 20 | 84,596 | 1,025 |
| 8 | `div_mod_512` | 10 | 189,812 | 9,324 |
| 9 | `keccak_f1600` | 12 | 45,051 | 28,756 |
| 10 | `qm31_mul` | 3 | 405,399 | 240 |
| 11 | `bn254_fp_multiply` | 4 | 465,378 | 9,951 |
| 12 | `m31_mul` | 5 | 163,331 | 201 |
| 13 | `div_mod_256` | 7 | 32,488 | 11,901 |
| 14 | `ecrecover` | 6 | 43,264 | 9,055 |
| 15 | `sha256_wots_chain_16` | 2 | 128,065 | 128,065 |
| 16 | `full_multiply_512` | 8 | 41,968 | 13,976 |

Programs count distinct workloads once, including kernels and clients. Average and median are unweighted estimates in weight units (WU) across benefiting programs only. Rank uses weighted savings and expected reuse. [Method](METHOD.md) · [Share in Slack](impact/summary.md)

## Reading the results

- **Reach.** `full_add_256` helps 62 programs. Three account for 90% of its unweighted savings. That explains the gap between average and median.
- **Budget.** `keccak_f1600` brings 11 of the 12 programs it helps within their fixed budgets. Both P-256 programs remain over budget despite large savings.
- **Proofs and signatures.** `qm31_mul` could bring the Fibonacci STARK verifier within budget. The fixed-prefix variant of the WOTS family at #15 could do the same for stateless SHRINCS.
- **Sensitivity.** Without the BN254 pairing check, `p256_fe_multiply` ranks first. Savings overlap across jets and cannot be added.

## Remaining 23 families

| Rank | Candidate family | Programs benefiting / 253 | Average WU saved | Median WU saved |
| --- | --- | --- | --- | --- |
| 17 | `multiply_128` | 19 | 2,412 | 192 |
| 18 | `mod_multiply_512` | 4 | 36,027 | 12,323 |
| 19 | `sha512_compress` | 4 | 24,464 | 13,591 |
| 20 | `lt_256` | 47 | 1,060 | 219 |
| 21 | `div_mod_1024` | 4 | 26,046 | 9,764 |
| 22 | `bls12_381_fp_multiply` | 4 | 36,196 | 12,367 |
| 23 | `sha256_pair` | 7 | 4,249 | 17 |
| 24 | `full_subtract_512` | 15 | 3,629 | 509 |
| 25 | `blake3_compress_cv` | 1 | 129,061 | 129,061 |
| 26 | `ripemd160_compress` | 5 | 2,455 | 2,455 |
| 27 | `mod_add_512` | 4 | 5,278 | 509 |
| 28 | `mod_subtract_512` | 4 | 4,517 | 539 |
| 29 | `lt_512` | 12 | 975 | 211 |
| 30 | `signature_unpack` | 2 | 962 | 962 |
| 31 | `blake2b_compress` | 1 | 4,630 | 4,630 |
| 32 | `koalabear_add` | 1 | 6,383 | 6,383 |
| 33 | `blake2s_compress` | 1 | 3,252 | 3,252 |
| 34 | `secp256k1_ecdsa_verify` | 3 | 346 | 296 |
| 35 | `pubkey_unpack_neg` | 1 | 107 | 107 |
| 36 | `mod_multiply_256` | 2 | 163 | 163 |
| 37 | `bls12_381_fr_multiply` | 1 | 318 | 318 |
| 38 | `mod_add_256` | 2 | 58 | 58 |
| 39 | `mod_subtract_256` | 2 | 54 | 54 |

[Coverage](impact/projects.md) · [Family results](impact/families.md) · [Combined costs](impact/programs.md) · [Sensitivity and budgets](impact/sensitivity.md) · [Projections](impact/models.md) · [Data](data/impact/projects.tsv)
