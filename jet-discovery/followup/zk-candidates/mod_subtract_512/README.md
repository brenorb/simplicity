# `mod_subtract_512` (supplementary ZK candidate)

Not a registered jet. Outside the frozen candidate inventory; see [ZK-FIELD-ROUTES.md](../../../reports/ZK-FIELD-ROUTES.md).

| | |
| --- | --- |
| Type | `((Word512, Word512), Word512) → Word512` |
| Semantics (total) | as `mod_subtract_256` at 512 bits |
| Specification | `modSubSpec word512` in ZkField.hs |
| Price | 1616 mWU = 1.616 WU, ESTIMATE: `full_add_512` + `full_subtract_512` estimates |
| Reference test | 65/65 vectors agree with the Integer meaning ([followup-zk-candidate-check.txt](../../../reports/data/followup-zk-candidate-check.txt), `tools/ZkCandidateCheck.hs`) |

## Kernels that use it ([followup-zk-routes.tsv](../../../reports/data/followup-zk-routes.tsv))

| Kernel | Form | Route | Cost (WU, ESTIMATE) | Uses on worst path |
| --- | --- | --- | ---: | ---: |
| bls-fp-sub | canonical | modmul-512+addsub | 5.388 | 1 |
| bls-fp2-mul | param | modmul-512+addsub | 73.236 | 3 |
| bls-fp2-mul | specific | bls-fp+addsub | 55.971 | 3 |
| bls-miller-double-step | param | modmul-512+addsub | 4,194.816 | 141 |
| bls-miller-double-step | specific | bls-fp+addsub | 3,613.561 | 141 |
| bls-g1add-eip2537 | param | modmul-512+addsub | 1,040.082 | 6 |
| bls-g1add-eip2537 | specific | bls-fp+addsub | 971.022 | 6 |
