# `full_multiply_512` (supplementary ZK candidate)

Not a registered jet. Outside the frozen candidate inventory; see [ZK-FIELD-ROUTES.md](../../../reports/ZK-FIELD-ROUTES.md).

| | |
| --- | --- |
| Type | `((Word512, Word512), (Word512, Word512)) → Word1024` |
| Semantics (total) | a·b + c + d (never overflows 1024 bits) |
| Specification | `Arith.full_multiply word512` |
| Price | 944 mWU = 0.944 WU, ESTIMATE: 4 × `multiply_256` C-benchmark price (64 instead of 16 limb products) |
| Reference test | 65/65 vectors agree with the Integer meaning ([followup-zk-candidate-check.txt](../../../reports/data/followup-zk-candidate-check.txt), `tools/ZkCandidateCheck.hs`) |

## Kernels that use it ([followup-zk-routes.tsv](../../../reports/data/followup-zk-routes.tsv))

| Kernel | Form | Route | Cost (WU, ESTIMATE) | Uses on worst path |
| --- | --- | --- | ---: | ---: |
| bls-fp-mul | montgomery | u512-mul | 202.721 | 3 |
| bls-fp-mul | montgomery | u512 | 52.909 | 3 |
| bls-fp2-mul | montgomery | u512-mul | 1,275.044 | 9 |
| bls-fp2-mul | montgomery | u512 | 309.608 | 9 |
| bls-miller-double-step | montgomery | u512-mul | 60,846.172 | 303 |
| bls-miller-double-step | montgomery | u512 | 14,961.560 | 303 |
| bls-g1add-eip2537 | montgomery | u512-mul | 6,103.494 | 54 |
| bls-g1add-eip2537 | montgomery | u512 | 1,806.594 | 54 |
