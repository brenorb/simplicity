# `mod_multiply_512` (supplementary ZK candidate)

Not a registered jet. Outside the frozen candidate inventory; see [ZK-FIELD-ROUTES.md](../../../reports/ZK-FIELD-ROUTES.md).

| | |
| --- | --- |
| Type | `((Word512, Word512), Word512) → Word512` |
| Semantics (total) | a·b mod m from the exact 1024-bit product; m = 0 returns the low half of a·b |
| Specification | `modMulSpec word512` in ZkField.hs |
| Price | 2800 mWU = 2.800 WU, ESTIMATE: `full_multiply_512` estimate + 4 × `div_mod_512` C-benchmark price |
| Reference test | 24/24 vectors agree with the Integer meaning ([followup-zk-candidate-check.txt](../../../reports/data/followup-zk-candidate-check.txt), `tools/ZkCandidateCheck.hs`) |

## Kernels that use it ([followup-zk-routes.tsv](../../../reports/data/followup-zk-routes.tsv))

| Kernel | Form | Route | Cost (WU, ESTIMATE) | Uses on worst path |
| --- | --- | --- | ---: | ---: |
| bls-fp-mul | param | modmul-512 | 6.572 | 1 |
| bls-fp-mul | param | modmul-512+addsub | 6.572 | 1 |
| bls-fp2-mul | param | modmul-512 | 686.597 | 3 |
| bls-fp2-mul | param | modmul-512+addsub | 73.236 | 3 |
| bls-miller-double-step | param | modmul-512 | 41,035.123 | 101 |
| bls-miller-double-step | param | modmul-512+addsub | 4,194.816 | 101 |
| bls-g1add-eip2537 | param | modmul-512 | 2,521.164 | 12 |
| bls-g1add-eip2537 | param | modmul-512+addsub | 1,040.082 | 12 |
