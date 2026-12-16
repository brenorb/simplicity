# `bls12_381_fp_multiply` (supplementary ZK candidate)

Not a registered jet. Outside the frozen candidate inventory; see [ZK-FIELD-ROUTES.md](../../../reports/ZK-FIELD-ROUTES.md).

| | |
| --- | --- |
| Type | `(Word512, Word512) → Word512` |
| Semantics (total) | a·b mod p, p the BLS12-381 base-field prime (any inputs) |
| Specification | `blsFpMulSpec` in followup/src/JetDiscovery/Followup/Bls12381.hs |
| Price | 717 mWU = 0.717 WU, ESTIMATE: `bn254_fp_multiply` C-benchmark price × (6/4)² for 6-limb CIOS Montgomery |
| Reference test | 24/24 vectors agree with the Integer meaning ([followup-zk-candidate-check.txt](../../../reports/data/followup-zk-candidate-check.txt), `tools/ZkCandidateCheck.hs`) |

## Kernels that use it ([followup-zk-routes.tsv](../../../reports/data/followup-zk-routes.tsv))

| Kernel | Form | Route | Cost (WU, ESTIMATE) | Uses on worst path |
| --- | --- | --- | ---: | ---: |
| bls-fp-mul | specific | bls-fp | 0.817 | 1 |
| bls-fp-mul | specific | bls-fp+addsub | 0.817 | 1 |
| bls-fp2-mul | specific | bls-fp | 669.332 | 3 |
| bls-fp2-mul | specific | bls-fp+addsub | 55.971 | 3 |
| bls-miller-double-step | specific | bls-fp | 40,453.868 | 101 |
| bls-miller-double-step | specific | bls-fp+addsub | 3,613.561 | 101 |
| bls-g1add-eip2537 | specific | bls-fp | 2,452.104 | 12 |
| bls-g1add-eip2537 | specific | bls-fp+addsub | 971.022 | 12 |
