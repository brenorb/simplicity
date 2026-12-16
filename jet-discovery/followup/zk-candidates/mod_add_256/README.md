# `mod_add_256` (supplementary ZK candidate)

Not a registered jet. Outside the frozen candidate inventory; see [ZK-FIELD-ROUTES.md](../../../reports/ZK-FIELD-ROUTES.md).

| | |
| --- | --- |
| Type | `((Word256, Word256), Word256) → Word256` |
| Semantics (total) | t = a + b (257-bit); t − m mod 2^256 if t ≥ m, else t. Equals (a + b) mod m when a, b < m |
| Specification | `modAddSpec word256` in ZkField.hs |
| Price | 808 mWU = 0.808 WU, ESTIMATE: `full_add_256` + `full_subtract_256` estimates |
| Reference test | 75/75 vectors agree with the Integer meaning ([followup-zk-candidate-check.txt](../../../reports/data/followup-zk-candidate-check.txt), `tools/ZkCandidateCheck.hs`) |

## Kernels that use it ([followup-zk-routes.tsv](../../../reports/data/followup-zk-routes.tsv))

| Kernel | Form | Route | Cost (WU, ESTIMATE) | Uses on worst path |
| --- | --- | --- | ---: | ---: |
| bn254-fp-add | canonical | modmul-256+addsub | 3.044 | 1 |
| bls-fr-add | canonical | modmul-256+addsub | 3.044 | 1 |
