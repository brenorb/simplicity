Hey folks! I took gmax’s suggestion and used AI to build and test Simplicity programs to find missing Bitcoin jets. I reviewed 24 open soft-fork BIPs, modeled computations from 16 of them, and drew on ePrint and popular Ethereum and Solana contracts.

I compared 39 candidate jet families across 253 distinct workloads. Here are the top 16 by weighted savings and reuse. The average and median show estimated weight units saved per program that benefits.

`full_add_256` helps the most programs (62). `keccak_f1600` could bring 11 of the 12 programs it helps within budget. Two more could do the same for the Fibonacci STARK verifier (`qm31_mul`) and stateless SHRINCS (fixed-prefix WOTS, #15).

I’d love to hear which use cases I missed!

```
 #  Candidate              N     Avg WU  Median WU
 1  full_add_256          62    326,438        280
 2  full_subtract_256     54    284,421        251
 3  p256_fe_multiply       2  9,233,451  9,233,451
 4  multiply_256          15    708,960      6,068
 5  full_multiply_256     21    503,950      9,619
 6  ed25519_fe_multiply    1  2,358,810  2,358,810
 7  full_add_512          20     84,596      1,025
 8  div_mod_512           10    189,812      9,324
 9  keccak_f1600          12     45,051     28,756
10  qm31_mul               3    405,399        240
11  bn254_fp_multiply      4    465,378      9,951
12  m31_mul                5    163,331        201
13  div_mod_256            7     32,488     11,901
14  ecrecover              6     43,264      9,055
15  sha256_wots_chain_16   2    128,065    128,065
16  full_multiply_512      8     41,968     13,976
N = programs benefiting out of 253.
```
