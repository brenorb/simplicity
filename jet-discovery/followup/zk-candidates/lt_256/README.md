# `lt_256` (supplementary ZK candidate)

Not a registered jet. Outside the frozen candidate inventory; see [ZK-FIELD-ROUTES.md](../../../reports/ZK-FIELD-ROUTES.md).

| | |
| --- | --- |
| Type | `(Word256, Word256) → Bit` |
| Semantics (total) | a < b |
| Specification | `Arith.lt word256` |
| Price | 284 mWU = 0.284 WU, ESTIMATE: 4 × Lt64 benchmark |
| Reference test | 75/75 vectors agree with the Integer meaning ([followup-zk-candidate-check.txt](../../../reports/data/followup-zk-candidate-check.txt), `tools/ZkCandidateCheck.hs`) |
