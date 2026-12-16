# Zero-knowledge field routes (supplementary)

**Current results** · [Full ranking](RANKING-IMPACT-ONLY.md) · [All programs](impact/programs.md). Registry and rank references below describe this individual study.

This report adds evidence for verifying zero-knowledge proofs on Bitcoin Simplicity. It prices one field multiplication, addition and subtraction for BN254 Fp, BLS12-381 Fp and BLS12-381 Fr along four routes. It then extrapolates to whole BLS12-381 Groth16 and KZG verifiers against the 400 kWU standard transaction weight. It is supplementary, like [FOLLOW-UP.md](FOLLOW-UP.md): the frozen tables in [RECOMMENDATIONS.md](RECOMMENDATIONS.md) and the candidate READMEs are unchanged.

## Answer

- **BN254 already fits with existing jets.** The secp256k1 CRT-Montgomery product (simple-groth16's technique) costs **12.947 WU** on the Bitcoin cost model. That is cheaper than a full set of raw u256 jets would give (22.717 WU, ESTIMATE). simple-groth16 measures a whole BN254 Groth16 verifier at 48,647 WU on the Elements cost model, using that product; it needs no padding and fits well under 400 kWU.
- **BLS12-381 does not fit with existing jets.** CRT cannot reach 381-bit products. Montgomery multiplication from 64-bit jets costs 1,177.8 WU per Fp product, which puts a Groth16 verifier at 2.0–3.4 M WU (ESTIMATE), 5–8× the 400 kWU limit.
- **A parameterized `mod_multiply_512` plus fused `mod_add_512`/`mod_subtract_512` makes BLS12-381 Groth16 and KZG fit**: 19–79 kWU and 27–115 kWU (ESTIMATE). A raw u512 family lands at 152–433 kWU, which may or may not fit. A BLS-specific multiply adds little over the parameterized one, because additions then dominate.
- **The proposed u256/u512 integer sets are not enough on their own for BLS12-381** ([below](#the-proposed-u256u512-jet-sets-checked)). With them, Groth16 lands at 152–433 kWU. They lack a 1024-bit division for plain reduction and fused modular add/subtract. With `div_mod_1024` and `mod_add`/`mod_subtract` added, it is 65–79 kWU.
- **Fused modular add/subtract matter as much as the multiply.** With a multiply jet but no add jet, the BLS Miller doubling step costs 40,454 WU; with both, 3,614 WU (11×).

## The proposed u256/u512 jet sets, checked

A proposal for native integer jets suggests, at both 256 and 512 bits: `full_add`, `full_subtract`, `full_multiply` (returning the double width), `div_mod` and `lt`. This section prices exactly that set as route `proposal`, then with the 1024-bit division a plain BLS12-381 reduction needs (`div_mod_1024`), then with fused `mod_add`/`mod_subtract`. Data: [followup-zk-routes-proposal.tsv](data/followup-zk-routes-proposal.tsv). `full_multiply_256` and `div_mod_1024` are new candidates; their specs agree with Integer semantics (75/75, 16/16).

| Kernel (WU, ESTIMATE) | Proposed sets, Montgomery | Proposed sets, plain reduction | + `div_mod_1024`, plain | + `div_mod_1024` + fused add/sub |
| --- | ---: | ---: | ---: | ---: |
| BN254 Fp / BLS12-381 Fr multiply | 30.661 | 12.248 (8.888 in the frozen kernel's form) | same | same |
| 256-bit add / subtract | 17.552 / 13.111 | | | 3.044 / 3.044 |
| BLS12-381 Fp multiply | 52.909 | 6,406.146 | 22.796 | 22.796 |
| BLS12-381 Fp add / subtract | 29.368 / 21.855 | | | 5.388 / 5.388 |
| Fp2 multiply | 309.608 | 19,369.319 | 219.269 | 121.908 |
| Miller doubling step | 14,961.560 | 656,638.497 | 11,920.147 | 5,833.440 |
| EIP-2537 G1ADD | 1,806.594 | 77,715.768 | 1,115.568 | 872.886 |
| BLS12-381 Groth16 (kWU) | 152 – 433 | | 65 – 433 | **65 – 79** |
| BLS12-381 KZG (kWU) | 220 – 626 | | 95 – 626 | **95 – 115** |

The proposal's claims against this evidence:

| Claim | Evidence here |
| --- | --- |
| Integer jets stop at 64 bits; 256-bit arithmetic exists only mod the secp256k1 primes | Matches the registered jet set (route "existing") |
| The BN254 verifiers rely on a CRT trick, with soundness from a bound-tracking generator | Confirmed: the CRT product needs exactness bounds. The kernel here replaces the generator with a local check (operands < 2^254): 12.947 WU bare, 77.906 WU with the check and wrapper. The "4.5 bits of headroom" figure was not checked |
| With u256 jets, BN254 arithmetic becomes plain, reusable code | Yes for auditability, and plain reduction (`full_multiply_256` + `div_mod_512`) costs 8.9–12.2 WU, below CRT's 12.9 WU. Montgomery on the same set costs 30.7 WU, worse than CRT. Canonical adds cost 17.6 WU against simple-groth16's lazy 2.6 WU, so fused `mod_add_256`/`mod_subtract_256` (3.0 WU) are needed for a plain-code verifier to match CRT |
| A BLS12-381 product becomes one `full_multiply_512` call | The product does, but the reduction does not. Montgomery needs 3 `full_multiply_512` per product (52.9 WU). A plain reduction needs a 1024-bit division the set lacks: without it, 6,406 WU, worse than Montgomery on existing jets (1,178 WU). With `div_mod_1024`, 22.8 WU |
| The BN254 verifier already spends about 95% of its budget | simple-groth16 measures 48.6 M of 52.7 M mWU (92%). That budget is witness-sized without padding. With padding, the limit is the 400 kWU standard transaction, of which BN254 Groth16 uses about 12% |
| Without u512, a BLS12-381 verifier is out of reach | Confirmed: 2.0–3.4 M WU on existing jets (ESTIMATE), 5–8× the limit |
| u512 is what unlocks BLS12-381 | Necessary but not sufficient. The proposed sets give 152–433 kWU, inside or over the limit depending on how much of the cost is additions. Adding `div_mod_1024` plus fused `mod_add_512`/`mod_subtract_512` gives 65–79 kWU, a clear fit |
| BLS12-381's 255-bit scalar field fits u256 | Yes. Fr products cost the same as BN254 Fp on every route, and the CRT route applies in principle too (r < 2^255) |
| BN254 has dropped to about 100-bit security | External claim, not checked here |
| Settle proofs on Liquid | All costs here use the Bitcoin Simplicity cost model. The Elements model is close: the same CRT product costs 12.947 vs 13.241 WU |

Suggested additions to the proposal, from this evidence:

1. `div_mod_1024`, or a parameterized `mod_multiply_512`, so BLS12-381 products reduce in 6.6–22.8 WU.
2. Fused `mod_add`/`mod_subtract` at 256 and 512 bits.
3. A plain `multiply_256` (no addends) next to `full_multiply_256`: feeding zero addends costs 2.6 WU per product (8.888 against 6.240 WU in the same kernel).

## The four routes

| Route | Meaning | Candidates |
| --- | --- | --- |
| (a) existing | Every registered Bitcoin jet, nothing new. Montgomery multiplication (R = 2^n) over 64-bit `multiply`/`add`/`subtract` jets; for BN254 also the CRT product over `fe_multiply`/`scalar_multiply`/`scalar_add` | none |
| (b) raw integers | 256- or 512-bit integer jets; reduction stays in Simplicity (Montgomery) | `multiply_256`, `full_add_256`, `full_subtract_256`, `lt_256`; `full_multiply_512`, `full_add_512`, `full_subtract_512`, `lt_512` |
| (c) parameterized | Modulus as an input: one jet family serves every field | `mod_multiply_256/512`, `mod_add_256/512`, `mod_subtract_256/512` |
| (d) field-specific | One jet per field | `bn254_fp_multiply` (frozen), `bls12_381_fp_multiply`, `bls12_381_fr_multiply` |

All costs are Simplicity static cost bounds of a bare typed arrow, with no witness, canonical checks or equality wrapper, from [followup-zk-routes.tsv](data/followup-zk-routes.tsv). Rows on route (a) are measurements. Rows that use a candidate are ESTIMATEs, because candidate prices are ([prices](#new-candidates)).

### Multiply (WU)

| Field | (a) Montgomery, existing | (a) CRT, existing | (b) `multiply` only | (b) full integer family | (c) parameterized | (d) field-specific |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| BN254 Fp (254-bit) | 318.477 | **12.947** | 85.089 | 22.717 | 2.936 | 0.419 |
| BLS12-381 Fr (255-bit) | 318.477 | applies, not measured¹ | 85.089 | 22.717 | 2.936 | 0.419 |
| BLS12-381 Fp (381-bit) | 1,177.769 | impossible² | 202.721 | 52.909 | 6.572 | 0.817 |

¹ r < 2^255 meets the same exactness bound (S + m r < 2^511.6, so Q < 2^255.6 < n_s). The arrow uses the same jets with different constants. Its static cost should therefore equal 12.947 WU, but it was not run as an entry.
² Two 381-bit operands give a product up to 2^762. A Montgomery quotient over the secp256k1 field prime is then about 2^506, far above the scalar-order modulus n_s ≈ 2^256 it is recovered in. Only two native modular jets exist (field and scalar), so no CRT basis is large enough.

The same product with plain reduction (multiply, then `div_mod`) costs 3,802.336 WU on existing jets and 6.240 WU with `multiply_256` + `div_mod_512` (the frozen BN254 kernel). On BLS12-381 Fp it costs 10,319.370 WU on existing jets.

### Add and subtract (WU, canonical inputs and output)

| Field | (a) existing | (b) full integer family | (c)/(d) with fused `mod_add`/`mod_subtract` |
| --- | ---: | ---: | ---: |
| BN254 Fp / BLS12-381 Fr, add | 61.264 | 17.552 | 3.044 |
| BN254 Fp / BLS12-381 Fr, subtract | 56.823 | 13.111 | 3.044 |
| BLS12-381 Fp, add | 132.568 | 29.368 | 5.388 |
| BLS12-381 Fp, subtract | 125.055 | 21.855 | 5.388 |

On existing jets a 256-bit canonical add costs more than a whole CRT product. simple-groth16 avoids this with lazy additions (2.579 WU, no reduction) and static bounds.

### BLS12-381 kernels (WU)

| Kernel | (a) existing | (b) `full_multiply_512` only | (b) u512 family | (c) `mod_multiply_512` | (c) + fused add/sub | (d) `bls12_381_fp_multiply` | (d) + fused add/sub |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Fp2 multiply | 4,200.188 | 1,275.044 | 309.608 | 686.597 | 73.236 | 669.332 | 55.971 |
| Miller doubling step, line into Fp12 | 159,326.020 | 60,846.172 | 14,961.560 | 41,035.123 | 4,194.816 | 40,453.868 | 3,613.561 |
| EIP-2537 G1ADD (0x0b), full relation | 23,654.358 | 6,103.494 | 1,806.594 | 2,521.164 | 1,040.082 | 2,452.104 | 971.022 |

Candidate multiplicities on the worst path are in the TSV. The Miller step uses 101 Fp products, 157 modular adds and 141 modular subtracts. For comparison, BN254 ECADD (0x06) costs 9,330.693 WU on existing jets ([FOLLOW-UP.md](FOLLOW-UP.md#bn254)).

## BLS12-381 Groth16 and KZG against 400 kWU

All rows are ESTIMATEs from [zk_bls_estimate.py](../tools/zk_bls_estimate.py), output in [followup-bls12381-zk-estimate.tsv](data/followup-bls12381-zk-estimate.tsv).

Method A, relations at z, scales simple-groth16's measured BN254 Groth16 parts in two steps. First it re-counts the loop for BLS12-381's 63 doublings and 5 additions (|x| has 64 bits and Hamming weight 6), against BN254's 65 + 23. That gives 38.0 M BN254-equivalent mWU. Then it multiplies by the ratio of the route's BLS Fp cost to simple-groth16's F_p cost (13,241 mWU per product, 2,579 per addition). The product/addition split of simple-groth16's cost is not published, so each row is a range: low if everything scales like the cheaper ratio, high if like the dearer one. KZG (EIP-4844) has the same pairing-check shape, plus a fixed-base G1 multiplication (y·G1) and a fixed-base G2 multiplication (z·G2), priced as 1 + 3 public-input terms: 55.0 M BN254-equivalent mWU.

| Route | Fp mul ratio | Fp add ratio | Groth16 (kWU) | KZG point evaluation (kWU) | Fits 400 kWU |
| --- | ---: | ---: | ---: | ---: | --- |
| (a) existing jets | 88.9 | 51.4 | 1,954 – 3,381 | 2,827 – 4,892 | **no** |
| (b) u512 family | 4.00 | 11.39 | 152 – 433 | 220 – 626 | depends on the product/add split |
| (c) `mod_multiply_512` + fused add/sub | 0.50 | 2.09 | 19 – 79 | 27 – 115 | **yes** |
| (d) `bls12_381_fp_multiply` + fused add/sub | 0.06 | 2.09 | 2 – 79 | 3 – 115 | **yes** |

Size: field elements grow from 32 to 48 bytes, so the BN254 transaction (53,308 WU) scales to about 80 kWU before padding. The budget is witness bytes + 50 WU, and padding may raise it up to the standard limit. Every route that fits by cost also fits by size.

Method B, tower arithmetic, gives a measured lower bound. 68 × the measured Miller doubling step bounds ONE pair's Miller loop, with addition steps priced as doublings and no final exponentiation:

| Route | One-pair Miller loop, lower bound (kWU) |
| --- | ---: |
| (a) existing jets | 10,834 |
| (b) u512 family | 1,017 |
| (c) `mod_multiply_512` + fused add/sub | 285 |
| (d) `bls12_381_fp_multiply` + fused add/sub | 246 |

Groth16 needs three variable pairs and KZG two, plus a final exponentiation. Even with new jets, a direct tower pairing does not fit: relations at z (or another non-tower technique) is required. simple-groth16 measures the same 11.6× gap on BN254: 315,253 mWU per doubling step at z, against 3,644,556 mWU for the same step in the tower.

Assumptions of method A, none checked here:

- The residue-witness final-exponentiation check (eprint 2024/640) carries over to BLS12-381.
- simple-groth16's non-field costs (hashing, data movement) scale like field costs.
- The verifier is ported with the same step structure.
- Elements and Bitcoin cost models agree closely enough. The CRT product measured here, 12.947 WU, against simple-groth16's 13.241 WU suggests they do.

## BN254 Groth16 (supplementary to [bn254-groth16.md](bn254-groth16.md))

The frozen BN254 evidence prices a direct pairing at 17.9 M WU for one pair ([FOLLOW-UP.md](FOLLOW-UP.md#pairing)). That remains the cost of the EIP-197 relation done naively. simple-groth16 (BlockstreamResearch/simple-groth16, commit f15fee08, MIT; data only, nothing run or copied) verifies Groth16 by checking the pairing equation's relations at a random point z instead. Its measurements, on the Elements cost model:

| simple-groth16 measurement | Value |
| --- | ---: |
| Groth16 verifier, one public input: program cost | 48,646,805 mWU |
| budget (witness bytes + 50) × 1000 | 52,699,000 mWU, no padding |
| pruned program / witness | 34,147 B / 18,432 B |
| transaction | 53,308 WU |
| parts: loop (88 steps) / public input / end / setup | 38.19 M / 5.66 M / 2.68 M / 2.06 M mWU |
| F_p product / squaring / constant product / addition | 13,241 / 10,966 / 8,923 / 2,579 mWU |
| each extra public input | about 6.2–6.6 M mWU |
| fflonk, SHA-256 transcript: program / padded budget / transaction | 123.2 M mWU / 125.5 M / 126.6 kWU |
| fflonk, Keccak transcript | 172.0 M mWU / 183.9 M / 185.3 kWU |

What this follow-up measured on the Bitcoin cost model:

- The CRT-Montgomery product as a Bitcoin Simplicity arrow over `fe_multiply`, `scalar_multiply` and `scalar_add`: **12,947 mWU**, against 13,241 on Elements.
- The kernel `followup-bn254-fp-multiply-crt`, including the operand bound check (both operands below 2^254, which makes the result exact) and an equality wrapper: 77,906 mWU, 8/8 vectors. Rejects include a congruent but non-exact quotient (Q + p) and an operand at 2^254.

ESTIMATE: simple-groth16's verifier ported to Bitcoin Simplicity would cost about the same, roughly 48.6 kWU, with existing jets only. New jets would cut cost, not decide feasibility.

## New candidates

Specifications are in [ZkField.hs](../followup/src/JetDiscovery/Followup/ZkField.hs) and [Bls12381.hs](../followup/src/JetDiscovery/Followup/Bls12381.hs), and registered in the supplementary overlay [ZkOverlay.hs](../followup/src/JetDiscovery/Followup/ZkOverlay.hs). They are not registered jets. Each has a README under [followup/zk-candidates/](../followup/zk-candidates/README.md), outside the frozen `candidates/` inventory. All 17 agree with their Integer meaning on 1,334 vectors, including a zero modulus and out-of-range operands ([followup-zk-candidate-check.txt](data/followup-zk-candidate-check.txt)).

| Candidate | Type | Semantics (total) | Price (mWU, ESTIMATE) | Price method |
| --- | --- | --- | ---: | --- |
| `full_add_256` | (Bit, (W256, W256)) → (Bit, W256) | a + b + c, carry out | 372 | 4 × FullAdd64 benchmark |
| `full_subtract_256` | (Bit, (W256, W256)) → (Bit, W256) | a − b − c, borrow out | 436 | 4 × FullSubtract64 |
| `lt_256` | (W256, W256) → Bit | a < b | 284 | 4 × Lt64 |
| `full_add_512` | (Bit, (W512, W512)) → (Bit, W512) | as above | 744 | 8 × FullAdd64 |
| `full_subtract_512` | (Bit, (W512, W512)) → (Bit, W512) | as above | 872 | 8 × FullSubtract64 |
| `lt_512` | (W512, W512) → Bit | a < b | 568 | 8 × Lt64 |
| `full_multiply_512` | ((W512, W512), (W512, W512)) → W1024 | a b + c + d | 944 | 4 × `multiply_256` C-benchmark |
| `mod_multiply_256` | ((W256, W256), W256) → W256 | a b mod m; m = 0 gives low half of a b | 700 | `multiply_256` + `div_mod_512` C-benchmarks |
| `mod_multiply_512` | ((W512, W512), W512) → W512 | as above | 2,800 | `full_multiply_512` + 4 × `div_mod_512` |
| `mod_add_256` | ((W256, W256), W256) → W256 | t = a + b; t − m mod 2^256 if t ≥ m, else t | 808 | `full_add_256` + `full_subtract_256` |
| `mod_subtract_256` | ((W256, W256), W256) → W256 | a − b if a ≥ b, else a − b + m mod 2^256 | 808 | as above |
| `mod_add_512` | ((W512, W512), W512) → W512 | as `mod_add_256` | 1,616 | `full_add_512` + `full_subtract_512` |
| `mod_subtract_512` | ((W512, W512), W512) → W512 | as `mod_subtract_256` | 1,616 | as above |
| `bls12_381_fp_multiply` | (W512, W512) → W512 | a b mod p (BLS12-381) | 717 | `bn254_fp_multiply` C-benchmark × (6/4)² limbs |
| `bls12_381_fr_multiply` | (W256, W256) → W256 | a b mod r (BLS12-381) | 319 | `bn254_fp_multiply` C-benchmark |
| `full_multiply_256` | ((W256, W256), (W256, W256)) → W512 | a b + c + d | 236 | `multiply_256` C-benchmark (additions negligible) |
| `div_mod_1024` | (W1024, W1024) → (W1024, W1024) | (n div d, n mod d); d = 0 gives (0, n) | 1,856 | 4 × `div_mod_512` C-benchmark |

`mod_add`/`mod_subtract` equal (a ± b) mod m whenever a, b < m. Outside that range they are total and deterministic, as stated.

## Supplementary ranking for zero-knowledge verification

This ranking is by what each candidate changes for ZK verifiers. It is not a frozen tier.

| Rank | Candidate(s) | Effect | Why |
| ---: | --- | --- | --- |
| 1 | `mod_multiply_512` + `mod_add_512` + `mod_subtract_512` | BLS12-381 Groth16/KZG from 2.0–4.9 M WU to ≤ 115 kWU | Turns infeasible into feasible; one family serves every field up to 512 bits |
| 1 (alt.) | the proposed u256/u512 sets + `div_mod_1024` + fused add/sub | BLS12-381 Groth16/KZG to 65–79 / 95–115 kWU | Generic integer jets; products 3.5× costlier than `mod_multiply_512` but still a clear fit |
| 2 | `mod_add_256/512`, `mod_subtract_256/512` alone | 11× on the Miller step once any multiply jet exists | Additions dominate after the multiply is jetted |
| 3 | `full_multiply_512` + `full_add/subtract/lt_512` | BLS Groth16 to 152–433 kWU | General big-integer jets; fit uncertain |
| 4 | `bls12_381_fp_multiply` | Miller step 4,195 → 3,614 WU over rank 1 (−14%) | Little gain over the parameterized jet |
| 5 | `mod_multiply_256`, `mod_add/subtract_256` | BN254 product 12.9 → 2.9 WU, add 61 → 3 WU | BN254 already fits; cost, not feasibility |
| 6 | `multiply_256` (frozen), `div_mod_512` (frozen) | Montgomery 318 → 85 WU; plain reduction 6.2 WU | Already ranked in the frozen report |
| 7 | `full_add/subtract/lt_256` | u256 Montgomery 22.7 WU, worse than CRT on existing jets | No ZK case for BN254; auditability only (no bound tracking) |
| 8 | `bn254_fp_multiply` (frozen), `bls12_381_fr_multiply` | 0.42 WU product | Dominated by the parameterized `mod_multiply_256` |

## Supplementary cross-ecosystem rows

These rows supplement [CROSS-ECOSYSTEM-INTERFACES.md](CROSS-ECOSYSTEM-INTERFACES.md), whose "No corpus port" rows stay as published.

| EVM precompile | Interface | Supplementary status |
| --- | --- | --- |
| 0x0a | KZG point evaluation (EIP-4844) | ESTIMATE only: 2.8–4.9 M WU on existing jets; ≤ 115 kWU with route (c). Not built |
| 0x0b | BLS12-381 G1 addition (EIP-2537) | **Corpus port, measured.** `followup-eip2537-bls12381-g1add`: 118/118 vectors: the 115 go-ethereum vectors the typed relation can represent (the other 3 failing vectors have malformed input lengths) + 3 derived rejections, 23,661.726 WU with wrapper on existing jets |
| 0x0f | BLS12-381 pairing check (EIP-2537) | Integer reference passes all 112 typed go-ethereum vectors (of 115; 3 have malformed lengths). Miller doubling step measured (6/6 vectors, 160,986.668 WU with wrapper). A full Simplicity relation is not built: one tower Miller loop alone needs ≥ 10.8 M WU on existing jets |
| 0x0c–0x0e, 0x10, 0x11 | G1 MSM, G2 add/MSM, maps to curve | Unchanged: no corpus port |

## Measured kernels (with witness and wrapper)

From [followup-zk-kernels.txt](data/followup-zk-kernels.txt) (`tools/ZkKernelSmoke.hs`), existing jets only:

| Entry | Vectors | Cost (WU) |
| --- | --- | ---: |
| `followup-bls12381-fp-multiply-montgomery` | 8/8 | 1,318.845 |
| `followup-bls12381-fp-multiply-plain` | 8/8 | 10,460.446 |
| `followup-bls12381-fr-multiply-montgomery` | 8/8 | 383.436 |
| `followup-bls12381-fr-multiply-plain` | 8/8 | 3,870.655 |
| `followup-bls12381-fp2-multiply` | 5/5 | 4,487.592 |
| `followup-bls12381-miller-double-step` | 6/6 | 160,986.668 |
| `followup-eip2537-bls12381-g1add` | 118/118 | 23,661.726 |
| `followup-bn254-fp-multiply-crt` | 8/8 | 77.906 |
| `followup-bn254-fp-multiply-montgomery` | 6/6 | 383.436 |

The Integer reference ([Bls12381Ref.hs](../followup/src/JetDiscovery/Followup/Bls12381Ref.hs)) passes 235/235 checks ([followup-bls12381-reference.txt](data/followup-bls12381-reference.txt)): 115 G1ADD, 112 pairing and 8 constants, every go-ethereum vector the typed decoder can represent. No mismatch between the EIP-2537 vectors, the reference and the kernels was found.

## Not done, and why

- **A full BLS12-381 pairing or Groth16 verifier in Simplicity.** Method B shows the tower form does not fit even with new jets. Porting simple-groth16's relations-at-z verifier to BLS12-381 is a project of its own; the costs above are ESTIMATEs.
- **KZG point evaluation as a corpus entry.** Estimated only.
- **C sketches and benchmarks for the 15 new candidates.** Prices are scaled from existing benchmarks, as stated per row.
- **The full 15-hour cohort re-run.** Not repeated; the frozen run fingerprint is unchanged.

## Reproduce

From `jet-discovery/`, after `cabal build lib:jet-discovery`. Each tool's header gives its `ghc` line (`-ifollowup/src`).

```sh
dist-newstyle/followup-build/zk-kernel-smoke > reports/data/followup-zk-kernels.txt   # ~30 min, ~7 GB
dist-newstyle/followup-build/zk-routes > reports/data/followup-zk-routes.tsv
dist-newstyle/followup-build/zk-routes --routes proposal,proposal+div1024,proposal+div1024+addsub > reports/data/followup-zk-routes-proposal.tsv
dist-newstyle/followup-build/zk-candidate-check > reports/data/followup-zk-candidate-check.txt
dist-newstyle/followup-build/bls12381-ref-check
python3 -B tools/zk_bls_estimate.py > reports/data/followup-bls12381-zk-estimate.tsv
```
