# `full_multiply_256` (supplementary ZK candidate)

Not a registered jet. Outside the frozen candidate inventory. Added to price the proposed u256/u512 integer jet sets; see [ZK-FIELD-ROUTES.md](../../../reports/ZK-FIELD-ROUTES.md#the-proposed-u256u512-jet-sets-checked).

| | |
| --- | --- |
| Type | `((Word256, Word256), (Word256, Word256)) → Word512` |
| Semantics (total) | a·b + c + d (never overflows 512 bits) |
| Specification | `Arith.full_multiply word256` |
| Price | 236 mWU = 0.236 WU, ESTIMATE: `multiply_256` C-benchmark price; the two added words are negligible next to 16 limb products |
| Reference test | 75/75 vectors agree with the Integer meaning ([followup-zk-candidate-check.txt](../../../reports/data/followup-zk-candidate-check.txt), `tools/ZkCandidateCheck.hs`) |

## Kernels that use it ([followup-zk-routes-proposal.tsv](../../../reports/data/followup-zk-routes-proposal.tsv))

| Kernel | Form | Route | Cost (WU, ESTIMATE) | Uses on worst path |
| --- | --- | --- | ---: | ---: |
| bn254-fp-mul | montgomery | proposal | 30.661 | 3 |
| bn254-fp-mul | montgomery | proposal+div1024 | 30.661 | 3 |
| bn254-fp-mul | montgomery | proposal+div1024+addsub | 30.661 | 3 |
| bn254-fp-mul | param | proposal | 12.248 | 1 |
| bn254-fp-mul | param | proposal+div1024 | 12.248 | 1 |
| bn254-fp-mul | param | proposal+div1024+addsub | 12.248 | 1 |
| bn254-fp-mul | specific | proposal | 8.888 | 1 |
| bn254-fp-mul | specific | proposal+div1024 | 8.888 | 1 |
| bn254-fp-mul | specific | proposal+div1024+addsub | 8.888 | 1 |
| bn254-fp-mul | frozen-plain | proposal | 8.888 | 1 |
| bn254-fp-mul | frozen-plain | proposal+div1024 | 8.888 | 1 |
| bn254-fp-mul | frozen-plain | proposal+div1024+addsub | 8.888 | 1 |
| bls-fr-mul | montgomery | proposal | 30.661 | 3 |
| bls-fr-mul | montgomery | proposal+div1024 | 30.661 | 3 |
| bls-fr-mul | montgomery | proposal+div1024+addsub | 30.661 | 3 |
| bls-fr-mul | param | proposal | 12.248 | 1 |
| bls-fr-mul | param | proposal+div1024 | 12.248 | 1 |
| bls-fr-mul | param | proposal+div1024+addsub | 12.248 | 1 |
| bls-fr-mul | specific | proposal | 12.248 | 1 |
| bls-fr-mul | specific | proposal+div1024 | 12.248 | 1 |
| bls-fr-mul | specific | proposal+div1024+addsub | 12.248 | 1 |
| bls-fp-mul | param | proposal | 6,406.146 | 4 |
| bls-fp-mul | specific | proposal | 6,406.146 | 4 |
| bls-fp2-mul | param | proposal | 19,369.319 | 12 |
| bls-fp2-mul | specific | proposal | 19,369.319 | 12 |
| bls-miller-double-step | param | proposal | 656,638.497 | 404 |
| bls-miller-double-step | specific | proposal | 656,638.497 | 404 |
| bls-g1add-eip2537 | param | proposal | 77,715.768 | 48 |
| bls-g1add-eip2537 | specific | proposal | 77,715.768 | 48 |
