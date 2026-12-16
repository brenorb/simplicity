# `mod_multiply_256` (supplementary ZK candidate)

Not a registered jet. Outside the frozen candidate inventory; see [ZK-FIELD-ROUTES.md](../../../reports/ZK-FIELD-ROUTES.md).

| | |
| --- | --- |
| Type | `((Word256, Word256), Word256) → Word256` |
| Semantics (total) | a·b mod m from the exact 512-bit product; m = 0 returns the low half of a·b |
| Specification | `modMulSpec word256` in followup/src/JetDiscovery/Followup/ZkField.hs |
| Price | 700 mWU = 0.700 WU, ESTIMATE: `multiply_256` + `div_mod_512` C-benchmark prices |
| Reference test | 75/75 vectors agree with the Integer meaning ([followup-zk-candidate-check.txt](../../../reports/data/followup-zk-candidate-check.txt), `tools/ZkCandidateCheck.hs`) |

## Kernels that use it ([followup-zk-routes.tsv](../../../reports/data/followup-zk-routes.tsv))

| Kernel | Form | Route | Cost (WU, ESTIMATE) | Uses on worst path |
| --- | --- | --- | ---: | ---: |
| bn254-fp-mul | param | modmul-256 | 2.936 | 1 |
| bn254-fp-mul | param | modmul-256+addsub | 2.936 | 1 |
| bls-fr-mul | param | modmul-256 | 2.936 | 1 |
| bls-fr-mul | param | modmul-256+addsub | 2.936 | 1 |
