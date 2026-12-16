# `div_mod_1024` (supplementary ZK candidate)

Not a registered jet. Outside the frozen candidate inventory. Added to price the proposed u256/u512 integer jet sets; see [ZK-FIELD-ROUTES.md](../../../reports/ZK-FIELD-ROUTES.md#the-proposed-u256u512-jet-sets-checked).

| | |
| --- | --- |
| Type | `(Word1024, Word1024) → (Word1024, Word1024)` |
| Semantics (total) | (n div d, n mod d); d = 0 returns (0, n) |
| Specification | `Arith.div_mod word1024` |
| Price | 1856 mWU = 1.856 WU, ESTIMATE: 4 × `div_mod_512` C-benchmark price (schoolbook division over twice the limbs) |
| Reference test | 16/16 vectors agree with the Integer meaning ([followup-zk-candidate-check.txt](../../../reports/data/followup-zk-candidate-check.txt), `tools/ZkCandidateCheck.hs`) |

## Kernels that use it ([followup-zk-routes-proposal.tsv](../../../reports/data/followup-zk-routes-proposal.tsv))

| Kernel | Form | Route | Cost (WU, ESTIMATE) | Uses on worst path |
| --- | --- | --- | ---: | ---: |
| bls-fp-mul | param | proposal+div1024 | 22.796 | 1 |
| bls-fp-mul | param | proposal+div1024+addsub | 22.796 | 1 |
| bls-fp-mul | specific | proposal+div1024 | 22.796 | 1 |
| bls-fp-mul | specific | proposal+div1024+addsub | 22.796 | 1 |
| bls-fp2-mul | param | proposal+div1024 | 219.269 | 3 |
| bls-fp2-mul | param | proposal+div1024+addsub | 121.908 | 3 |
| bls-fp2-mul | specific | proposal+div1024 | 219.269 | 3 |
| bls-fp2-mul | specific | proposal+div1024+addsub | 121.908 | 3 |
| bls-miller-double-step | param | proposal+div1024 | 11,920.147 | 101 |
| bls-miller-double-step | param | proposal+div1024+addsub | 5,833.440 | 101 |
| bls-miller-double-step | specific | proposal+div1024 | 11,920.147 | 101 |
| bls-miller-double-step | specific | proposal+div1024+addsub | 5,833.440 | 101 |
| bls-g1add-eip2537 | param | proposal+div1024 | 1,115.568 | 12 |
| bls-g1add-eip2537 | param | proposal+div1024+addsub | 872.886 | 12 |
| bls-g1add-eip2537 | specific | proposal+div1024 | 1,115.568 | 12 |
| bls-g1add-eip2537 | specific | proposal+div1024+addsub | 872.886 | 12 |
