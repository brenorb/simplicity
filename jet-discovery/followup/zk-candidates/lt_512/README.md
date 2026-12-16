# `lt_512` (supplementary ZK candidate)

Not a registered jet. Outside the frozen candidate inventory; see [ZK-FIELD-ROUTES.md](../../../reports/ZK-FIELD-ROUTES.md).

| | |
| --- | --- |
| Type | `(Word512, Word512) → Bit` |
| Semantics (total) | a < b |
| Specification | `Arith.lt word512` |
| Price | 568 mWU = 0.568 WU, ESTIMATE: 8 × Lt64 benchmark |
| Reference test | 65/65 vectors agree with the Integer meaning ([followup-zk-candidate-check.txt](../../../reports/data/followup-zk-candidate-check.txt), `tools/ZkCandidateCheck.hs`) |

## Kernels that use it ([followup-zk-routes.tsv](../../../reports/data/followup-zk-routes.tsv))

| Kernel | Form | Route | Cost (WU, ESTIMATE) | Uses on worst path |
| --- | --- | --- | ---: | ---: |
| bls-g1add-eip2537 | montgomery | u512 | 1,806.594 | 6 |
