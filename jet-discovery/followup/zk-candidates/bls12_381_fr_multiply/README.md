# `bls12_381_fr_multiply` (supplementary ZK candidate)

Not a registered jet. Outside the frozen candidate inventory; see [ZK-FIELD-ROUTES.md](../../../reports/ZK-FIELD-ROUTES.md).

| | |
| --- | --- |
| Type | `(Word256, Word256) → Word256` |
| Semantics (total) | a·b mod r, r the BLS12-381 group order (any inputs) |
| Specification | `blsFrMulSpec` in Bls12381.hs |
| Price | 319 mWU = 0.319 WU, ESTIMATE: `bn254_fp_multiply` C-benchmark price (same 4-limb work) |
| Reference test | 75/75 vectors agree with the Integer meaning ([followup-zk-candidate-check.txt](../../../reports/data/followup-zk-candidate-check.txt), `tools/ZkCandidateCheck.hs`) |

## Kernels that use it ([followup-zk-routes.tsv](../../../reports/data/followup-zk-routes.tsv))

| Kernel | Form | Route | Cost (WU, ESTIMATE) | Uses on worst path |
| --- | --- | --- | ---: | ---: |
| bls-fr-mul | specific | bls-fr | 0.419 | 1 |
| bls-fr-mul | specific | bls-fr+addsub | 0.419 | 1 |
