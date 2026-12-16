# Projections outside the measured ranking

[Ranking](../RANKING-IMPACT-ONLY.md) · [Field routes](../ZK-FIELD-ROUTES.md) · [Expansion](../CORPUS-EXPANSION.md)

These estimates combine operations. A lower bound below budget leaves feasibility open. Client rows have no on-chain budget.

## BLS12-381

Groth16 and KZG use the relations-at-z projection. The tower rows cover a single Miller loop only. Read against the separate 400 kWU policy reference.

| Workload | Route | Estimate WU | Against 400 kWU |
| --- | --- | --- | --- |
| groth16-relations-at-z | existing jets (Montgomery) | 1,953,692–3,380,711 | no |
| groth16-relations-at-z | raw u512 family | 151,872–432,805 | depends |
| groth16-relations-at-z | mod_multiply_512 + mod_add/sub_512 | 18,865–79,404 | yes |
| groth16-relations-at-z | bls12_381_fp_multiply + mod_add/sub_512 | 2,345–79,404 | yes |
| groth16-relations-at-z | proposed u256+u512 sets (Montgomery) | 151,872–432,805 | depends |
| groth16-relations-at-z | proposed sets + div_mod_1024 (plain reduction) | 65,434–432,805 | depends |
| groth16-relations-at-z | proposed sets + div_mod_1024 + mod_add/sub | 65,434–79,404 | yes |
| kzg-eip4844-relations-at-z | existing jets (Montgomery) | 2,827,228–4,892,297 | no |
| kzg-eip4844-relations-at-z | raw u512 family | 219,777–626,320 | depends |
| kzg-eip4844-relations-at-z | mod_multiply_512 + mod_add/sub_512 | 27,299–114,908 | yes |
| kzg-eip4844-relations-at-z | bls12_381_fp_multiply + mod_add/sub_512 | 3,394–114,908 | yes |
| kzg-eip4844-relations-at-z | proposed u256+u512 sets (Montgomery) | 219,777–626,320 | depends |
| kzg-eip4844-relations-at-z | proposed sets + div_mod_1024 (plain reduction) | 94,692–626,320 | depends |
| kzg-eip4844-relations-at-z | proposed sets + div_mod_1024 + mod_add/sub | 94,692–114,908 | yes |
| one-pair-miller-loop-tower-lower-bound | existing jets (Montgomery) | ≥ 10,834,169 | no |
| one-pair-miller-loop-tower-lower-bound | raw u512 family | ≥ 1,017,386 | no |
| one-pair-miller-loop-tower-lower-bound | mod_multiply_512 + mod_add/sub_512 | ≥ 285,247 | lower bound only |
| one-pair-miller-loop-tower-lower-bound | bls12_381_fp_multiply + mod_add/sub_512 | ≥ 245,722 | lower bound only |
| one-pair-miller-loop-tower-lower-bound | proposed u256+u512 sets (Montgomery) | ≥ 1,017,386 | no |
| one-pair-miller-loop-tower-lower-bound | proposed sets + div_mod_1024 (plain reduction) | ≥ 810,570 | no |
| one-pair-miller-loop-tower-lower-bound | proposed sets + div_mod_1024 + mod_add/sub | ≥ 396,674 | lower bound only |

## Other projections

[Assumptions and formulas](../data/corpus-expansion/estimates.tsv)

| Workload | Estimated WU | Against 4,000,050 WU |
| --- | --- | --- |
| ml-dsa-44-full | 268,337–274,481 | yes |
| ml-dsa-44-full (keccak_f1600 candidate) | 220,410–226,554 | yes |
| falcon-512-full | 167,955–180,243 | yes |
| uov-Ip (GF(256), n=119, m=45) | ≥ 11,922,800 | no |
| uov-Ip (GF(256), n=119, m=45) (gf_mul candidate) | ≥ 504,255 | open |
| uov-Is (GF(16), n=160, m=64) | ≥ 14,409,693 | no |
| uov-Is (GF(16), n=160, m=64) (gf_mul candidate) | ≥ 1,290,421 | open |
| mayo-1 | 54,244,432–66,434,192 | no |
| mayo-1 (gf_mul candidate) | 4,874,637–5,970,061 | no |
| wesolowski-vdf-full (2048-bit, 128-bit l) | 2,266,348–3,053,606 | yes |
| rsa-accumulator-update (direct, 256-bit prime) | 3,984,001–6,107,211 | depends |
| rsa-accumulator-update (Wesolowski PoE) | 2,266,348–3,053,606 | yes |
| ecvrf-p256-sswu | 20,120,397–22,132,437 | no |
| ecvrf-p256-sswu (P-256 candidates) | 1,630,737–1,793,811 | yes |
| bulletproof-range-64 | ≥ 11,572 | open |
| bulletproof-confidential-pool (2 outputs, aggregated) | ≥ 21,914 | open |
| bitcoin-monero-complete-swap (cross-curve DLEQ) | ≥ 1,474,564,176 | no |
| bitcoin-monero-complete-swap (Ed25519 candidates) | ≥ 281,110,900 | no |
| app-bolt11-invoice-client | 11,395–24,470 | — |
| app-bolt7-funding-gossip-client (channel_announcement) | ≥ 987 | — |
| app-bip324-v2-packet-client (64-byte packet) | ≥ 29,661 | — |
| app-taproot-assets-transfer-client (MS-SMT proof only) | ≥ 1,160 | — |
