# `full_subtract_512` (supplementary ZK candidate)

Not a registered jet. Outside the frozen candidate inventory; see [ZK-FIELD-ROUTES.md](../../../reports/ZK-FIELD-ROUTES.md).

| | |
| --- | --- |
| Type | `(Bit, (Word512, Word512)) → (Bit, Word512)` |
| Semantics (total) | a − b − borrow-in; borrow-out and result mod 2^512 |
| Specification | `Arith.full_subtract word512` |
| Price | 872 mWU = 0.872 WU, ESTIMATE: 8 × FullSubtract64 benchmark |
| Reference test | 130/130 vectors agree with the Integer meaning ([followup-zk-candidate-check.txt](../../../reports/data/followup-zk-candidate-check.txt), `tools/ZkCandidateCheck.hs`) |

## Kernels that use it ([followup-zk-routes.tsv](../../../reports/data/followup-zk-routes.tsv))

| Kernel | Form | Route | Cost (WU, ESTIMATE) | Uses on worst path |
| --- | --- | --- | ---: | ---: |
| bls-fp-mul | montgomery | u512 | 52.909 | 1 |
| bls-fp-add | canonical | u512 | 29.368 | 1 |
| bls-fp-sub | canonical | u512 | 21.855 | 1 |
| bls-fp2-mul | montgomery | u512 | 309.608 | 8 |
| bls-miller-double-step | montgomery | u512 | 14,961.560 | 399 |
| bls-g1add-eip2537 | montgomery | u512 | 1,806.594 | 30 |
