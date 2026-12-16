# `full_add_256` (supplementary ZK candidate)

Not a registered jet. Outside the frozen candidate inventory; see [ZK-FIELD-ROUTES.md](../../../reports/ZK-FIELD-ROUTES.md).

| | |
| --- | --- |
| Type | `(Bit, (Word256, Word256)) → (Bit, Word256)` |
| Semantics (total) | a + b + carry-in; returns carry-out and the low 256 bits |
| Specification | `Arith.full_add word256` (Simplicity library) |
| Price | 372 mWU = 0.372 WU, ESTIMATE: 4 × FullAdd64 benchmark |
| Reference test | 150/150 vectors agree with the Integer meaning ([followup-zk-candidate-check.txt](../../../reports/data/followup-zk-candidate-check.txt), `tools/ZkCandidateCheck.hs`) |

## Kernels that use it ([followup-zk-routes.tsv](../../../reports/data/followup-zk-routes.tsv))

| Kernel | Form | Route | Cost (WU, ESTIMATE) | Uses on worst path |
| --- | --- | --- | ---: | ---: |
| bn254-fp-mul | montgomery | u256 | 22.717 | 2 |
| bn254-fp-add | canonical | u256 | 17.552 | 1 |
| bn254-fp-sub | canonical | u256 | 13.111 | 1 |
| bls-fr-mul | montgomery | u256 | 22.717 | 2 |
| bls-fr-add | canonical | u256 | 17.552 | 1 |
| bls-fr-sub | canonical | u256 | 13.111 | 1 |
