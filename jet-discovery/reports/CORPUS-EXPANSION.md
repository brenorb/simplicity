# Corpus expansion: programs the corpus did not have

**Current results** · [Full ranking](RANKING-IMPACT-ONLY.md) · [All programs](impact/programs.md). Registry and rank references below describe this individual study.

Everything here is supplementary, like [FOLLOW-UP.md](FOLLOW-UP.md): the frozen
tables, ranking and candidate READMEs are unchanged and hash-pinned. New
Haskell is under `followup/src/`, new tools under `tools/`, new external data
under `vendor-specs-followup/` ([manifest](../vendor-specs-followup/MANIFEST.md)).
Costs are static bounds under the existing Bitcoin jets. `BUDGET_MAX` is
4,000,050 WU. "Fixed-stack" is the corpus's ASSUMPTION budget (witness stack
bytes + 50 WU, [METHOD.md](METHOD.md)). Hypothetical prices are ESTIMATE.

## Summary

| | Built and vectored | Measured only, or kernel + ESTIMATE | Dropped |
| --- | ---: | ---: | ---: |
| A. Observed SimplicityHL programs | 52 (authors' suites: 23 + 69 + 4 + 530 + 4 tests) | 24 measured, no runnable suite | 0 (3 suites unavailable, see below) |
| B. Crypto verifiers | 3 (RSA-PSS-2048, Falcon-512 core, BIP 340 batch) | 10 ESTIMATE (+ GF(2^8)/GF(2^4) kernels) | 2 (HAWK, SQIsign) |
| C. Bitcoin/Lightning clients | 1 (BOLT 3 justice key) | 4 ESTIMATE (+ bech32 kernel) | 7 (full-text gate) |

What it adds to the ranking:

1. **RSA-PSS-2048 verification fits today: 204,092 WU (5.1%)**, 99/99
   Wycheproof cases. Hinted modular multiplication (11.9k WU) is 6.5× cheaper
   than the `div_mod` reduction FOLLOW-UP used. RSA-group proofs follow:
   Wesolowski VDF and an RSA-accumulator update via a proof of exponentiation
   are 2.3–3.1M WU (ESTIMATE, fit). A direct accumulator update straddles the
   limit.
2. **Lattice signatures fit with existing jets.** The Falcon-512 core is
   measured at 66,598 WU (8/8 vectors). Falcon-512 in full is 168–180k WU
   (ESTIMATE, 4.5%), and ML-DSA-44 268–274k WU (ESTIMATE, 6.9%). Neither needs
   a new jet; `keccak_f1600` saves 18%.
3. **Multivariate signatures need a small-field multiply jet.**
   - UOV is 3–3.6× over `BUDGET_MAX` with table-based GF(2^8)/GF(2^4)
     multiplication.
   - A `multiply_8`-shaped `gf_mul` candidate brings uov-Ip to 12.6% and
     uov-Is to 32%.
   - MAYO-1 stays over budget even then (4.9–6.0M WU), so it needs an m-lane
     vector jet.

   These are new candidates, not in the registry.
4. **Batch verification and aggregation need an n-term MSM jet.** BIP 340 batch
   verification of 4 signatures costs 3,783 WU, 17× four separate
   `bip_0340_verify` calls (220 WU). The registered `signature_unpack`
   candidate gains a second matched group (saves 1,710 WU).
5. **Real SimplicityHL programs match no registered candidate.** Over 76
   distinct observed programs, cost is dominated by combinators, and mostly
   by `for_while` loops over wide counters. `multisig_n_of_3` costs 2.50M WU
   (62.6% of `BUDGET_MAX`) because a `u16` counter charges 65,536 iterations.
   This is demand evidence about authoring and static bounds, not about jets.
6. **Lightning clients are cheap except encodings.**
   - The BOLT 3 justice-key client costs 1,070 WU (9/9 vectors) and fits even
     the fixed-stack budget.
   - BOLT 7 `channel_announcement` is about 987 WU (ESTIMATE).
   - BOLT 11's bech32 checksum costs 18.8 WU per character (no jet).
7. **Still far out of reach:**
   - the Monero cross-curve DLEQ swap (281M WU even with the Ed25519
     candidates);
   - ECVRF-P256 without the P-256 candidates (20–22M WU; 1.6–1.8M WU, so it
     fits, with them).

## Track A: observed SimplicityHL programs

I measured programs from nine Simplicity projects. The inventory records
source hashes and Git revisions where available. The [compiler script](../tools/observed_simf_compile.py)
and [decoder](../followup/src/JetDiscovery/Followup/ObservedSimf.hs) implement the following steps.

- each repository is compiled with the SimplicityHL its `Cargo.lock` pins;
- a missing deployment parameter becomes its type's zero value (static cost
  depends only on types);
- the decoded CMR equals simc's for all 76 programs (4 need a `fail` stand-in);
- Elements-only jets (assets, amounts, issuance) become witness stand-ins of
  the same type, so the Bitcoin column is a port, said explicitly. Same-name,
  same-type transaction jets are kept.

Data: [observed-simf-inventory.tsv](data/observed-simf-inventory.tsv) (source metadata),
[observed-simf-measure.tsv](data/observed-simf-measure.tsv) (measure),
[observed-suites.tsv](data/corpus-expansion/observed-suites.tsv) (authors'
suites). Tables below: `python3 tools/observed_simf_summary.py`.

**Vectors.** The vectors are the authors' own regtest suites at the pinned
commits, run with the `simplex` CLI built from the `smplx` tag that matches
each repository's SDK. A suite runs the contracts with real deployment
parameters, so its CMR differs from the zero-parameter compile; structure and
static cost do not. A program counts as built when its repository's suite
passes. Programs from repositories with no runnable suite are measured, but
not counted.

**What it adds to the ranking.**

- **No registered candidate jet matches any of the 76 programs.** Their jet
  cost is in the existing jets: SHA-256 contexts, `output_hash`,
  `input_script_hash`, `build_taptweak`, 64-bit arithmetic and, in 13
  programs, `bip_0340_verify`. Real developers so far write covenant
  bookkeeping, not new cryptography. The candidate families are not
  strengthened by this cohort, and none is weakened: these programs never
  needed them.
- **Combinator overhead, not jets, is the cost.** In 65 of 76 programs
  combinators cost more than jets, and all 7 programs over the fixed-stack
  budget are combinator-dominated. The main cause is `for_while`, whose static
  bound charges every iteration the counter type allows:
  - `multisig_n_of_3`: a `u16` counter, 65,536 iterations of
    `output_hash` + `sha_256_ctx_8_add_32`. It costs **2,502,340.574 WU,
    62.6% of `BUDGET_MAX`**, from a contract whose tests use at most 3
    outputs.
  - `issuance_factory`, `vote` and `auth`: `u8` counters, 256 iterations each.
  - The `simplicityhl-std` u256 `api`/`div` drivers: long unrolled u256
    arithmetic built from 64-bit jets.

  This is a SimplicityHL authoring and pricing issue. A jet for the loop body
  would not remove it; what would is a smaller counter type, or an existing
  aggregate jet (Elements' `outputs_hash` for the multisig case). It is
  reported here as evidence for the frozen report's point that static bounds
  charge the worst case.
- **Median cost is 126.6 WU** on Bitcoin. The port changes cost little: the
  Bitcoin bound is within 13% of the Elements one for every program, and
  lower where Elements-only jets become stand-ins or a shared transaction jet
  is priced differently.

Every distinct compiled program (fixed-stack uses its own program and witness sizes):

| Repository | Program | Compiler | Elements WU | Bitcoin WU | % BUDGET_MAX | Fixed-stack | Stand-ins | Heaviest jets | Authors' suite |
| --- | --- | --- | ---: | ---: | ---: | --- | ---: | --- | --- |
| simplicity-contracts | `crates/contracts/simf/option_offer.simf` | 0.6.0 | 269.588 | 240.907 | 0.006 | fits | 2 | Eq256, Verify, ConstWord | 23/23 passed |
| simplicity-contracts | `crates/contracts/simf/options.simf` | 0.6.0 | 2,156.654 | 2,164.304 | 0.054 | deficit 34 | 4 | Generate, Scale, HashToCurve | 23/23 passed |
| simplicity-contracts | `crates/contracts/src/state_management/array_tr_storage/source_simf/array_tr_storage.simf` | 0.6.0 | 656.548 | 625.212 | 0.016 | fits | 0 | BuildTaptweak, Sha256Ctx8Add32, BuildTapbranch | 23/23 passed |
| simplicity-contracts | `crates/contracts/src/state_management/bytes32_tr_storage/source_simf/bytes32_tr_storage.simf` | 0.6.0 | 373.038 | 343.067 | 0.009 | fits | 0 | BuildTaptweak, BuildTapbranch, Sha256Ctx8Add32 | 23/23 passed |
| simplicity-contracts | `crates/contracts/src/state_management/simple_storage/source_simf/simple_storage.simf` | 0.6.0 | 163.226 | 150.478 | 0.004 | fits | 3 | Bip0340Verify, ConstWord, Eq256 | 23/23 passed |
| simplicity-lending | `crates/contracts/simf/asset_auth.simf` | 0.5.0 | 63.411 | 54.491 | 0.001 | fits | 3 | ConstWord, Some1, Eq256 | 69/69 passed |
| simplicity-lending | `crates/contracts/simf/asset_auth_vault.simf` | 0.5.0 | 152.945 | 136.517 | 0.003 | fits | 3 | Some1, ConstWord, Eq256 | 69/69 passed |
| simplicity-lending | `crates/contracts/simf/issuance_factory.simf` | 0.5.0 | 28,764.686 | 25,168.710 | 0.629 | deficit 23,703 | 9 | Some1, Verify, Low1 | 69/69 passed |
| simplicity-lending | `crates/contracts/simf/lending.simf` | 0.5.0 | 1,045.852 | 984.096 | 0.025 | fits | 3 | BuildTaptweak, Some1, BuildTapbranch | 69/69 passed |
| simplicity-lending | `crates/contracts/simf/script_auth.simf` | 0.5.0 | 8.817 | 8.763 | 0.000 | fits | 0 | ConstWord, Eq256, InputScriptHash | 69/69 passed |
| simplicity-prediction-market | `contracts/simf/prediction_price_tick.simf` | 0.8.0 | 356.174 | 332.177 | 0.008 | fits | 3 | BuildTaptweak, Bip0340Verify, ConstWord | not run |
| simplicity-native-multisig | `crates/contracts/simf/multisig_n_of_3.simf` | 0.5.0 | 2,635,428.853 | 2,502,340.574 | 62.558 | deficit 2,499,805 | 0 | Sha256Ctx8Add32, OutputHash, Some1 | 4/4 passed |
| simplicity-native-multisig | `crates/contracts/simf/vote.simf` | 0.5.0 | 6,335.680 | 6,398.085 | 0.160 | deficit 5,779 | 0 | Some1, Eq256, InputScriptHash | 4/4 passed |
| simplicityhl-std | `simf/tests/asserts.simf` | 0.7.2 | 188.471 | 186.976 | 0.005 | fits | 0 | Eq8, Rightmost16_8, Leftmost16_8 | 530/530 passed |
| simplicityhl-std | `simf/tests/binary.simf` | 0.7.2 | 47.112 | 51.485 | 0.001 | fits | 0 | Some1, And1, Verify | 530/530 passed |
| simplicityhl-std | `simf/tests/mock.simf` | 0.7.2 | 0.100 | 0.100 | 0.000 | fits | 0 |  | 530/530 passed |
| simplicityhl-std | `simf/tests/op_return.simf` | 0.7.2 | 15.944 | 14.565 | 0.000 | fits | 1 | Some1, Eq8, RightPadLow32_64 | 530/530 passed |
| simplicityhl-std | `simf/tests/secp256k1/operations.simf` | 0.7.2 | 467.753 | 468.699 | 0.012 | fits | 0 | Decompress, GejYIsOdd, FeAdd | 530/530 passed |
| simplicityhl-std | `simf/tests/u1/convert.simf` | 0.7.2 | 81.670 | 81.454 | 0.002 | fits | 0 | Some1, Rightmost16_8, Eq8 | 530/530 passed |
| simplicityhl-std | `simf/tests/u128/bit.simf` | 0.7.2 | 127.484 | 127.153 | 0.003 | fits | 0 | Some1, Eq64, And1 | 530/530 passed |
| simplicityhl-std | `simf/tests/u128/comparison.simf` | 0.7.2 | 48.700 | 49.037 | 0.001 | fits | 0 | Some1, Eq8, Lt64 | 530/530 passed |
| simplicityhl-std | `simf/tests/u128/convert.simf` | 0.7.2 | 323.954 | 312.669 | 0.008 | fits | 0 | Rightmost16_8, Verify, Leftmost16_8 | 530/530 passed |
| simplicityhl-std | `simf/tests/u128/math/api.simf` | 0.7.2 | 1,340.302 | 1,342.912 | 0.034 | fits | 0 | Some1, FullAdd64, Multiply64 | 530/530 passed |
| simplicityhl-std | `simf/tests/u128/math/primitives.simf` | 0.7.2 | 1,204.765 | 1,208.114 | 0.030 | fits | 0 | Some1, Eq64, FullAdd64 | 530/530 passed |
| simplicityhl-std | `simf/tests/u128/mul_div.simf` | 0.7.2 | 2,892.638 | 2,900.034 | 0.072 | fits | 0 | Some1, FullAdd64, Multiply64 | 530/530 passed |
| simplicityhl-std | `simf/tests/u16/convert.simf` | 0.7.2 | 92.593 | 90.695 | 0.002 | fits | 0 | Rightmost16_8, Leftmost16_8, Eq8 | 530/530 passed |
| simplicityhl-std | `simf/tests/u16/math.simf` | 0.7.2 | 105.983 | 102.343 | 0.003 | fits | 0 | Rightmost32_16, Leftmost32_16, Eq8 | 530/530 passed |
| simplicityhl-std | `simf/tests/u16/mul_div.simf` | 0.7.2 | 19.758 | 19.112 | 0.000 | fits | 0 | Rightmost32_16, Verify, LeftPadLow16_32 | 530/530 passed |
| simplicityhl-std | `simf/tests/u256/bit.simf` | 0.7.2 | 241.295 | 239.493 | 0.006 | fits | 0 | Or64, ConstWord, Subtract8 | 530/530 passed |
| simplicityhl-std | `simf/tests/u256/comparison.simf` | 0.7.2 | 122.568 | 123.217 | 0.003 | fits | 0 | Some1, Eq64, Lt64 | 530/530 passed |
| simplicityhl-std | `simf/tests/u256/convert.simf` | 0.7.2 | 725.367 | 704.653 | 0.018 | fits | 0 | Verify, Rightmost16_8, Leftmost16_8 | 530/530 passed |
| simplicityhl-std | `simf/tests/u256/math/add.simf` | 0.7.2 | 223.806 | 225.448 | 0.006 | fits | 0 | Some1, FullAdd64, Eq256 | 530/530 passed |
| simplicityhl-std | `simf/tests/u256/math/api.simf` | 0.7.2 | 7,058.386 | 7,077.134 | 0.177 | deficit 2,702 | 0 | Some1, FullAdd64, Multiply64 | 530/530 passed |
| simplicityhl-std | `simf/tests/u256/math/div.simf` | 0.7.2 | 5,637.967 | 5,650.364 | 0.141 | deficit 1,695 | 0 | Some1, Multiply64, FullAdd64 | 530/530 passed |
| simplicityhl-std | `simf/tests/u256/math/sub_mul.simf` | 0.7.2 | 1,881.133 | 1,884.806 | 0.047 | fits | 0 | Some1, FullAdd64, Multiply64 | 530/530 passed |
| simplicityhl-std | `simf/tests/u256/mul_div.simf` | 0.7.2 | 3,331.679 | 3,340.810 | 0.084 | fits | 0 | Some1, FullAdd64, Multiply64 | 530/530 passed |
| simplicityhl-std | `simf/tests/u32/convert.simf` | 0.7.2 | 121.287 | 117.801 | 0.003 | fits | 0 | Rightmost16_8, Leftmost16_8, Eq8 | 530/530 passed |
| simplicityhl-std | `simf/tests/u32/math.simf` | 0.7.2 | 112.996 | 109.279 | 0.003 | fits | 0 | Rightmost64_32, Leftmost64_32, Eq8 | 530/530 passed |
| simplicityhl-std | `simf/tests/u32/mul_div.simf` | 0.7.2 | 21.549 | 21.009 | 0.001 | fits | 0 | Rightmost64_32, Verify, Leftmost64_32 | 530/530 passed |
| simplicityhl-std | `simf/tests/u64/convert.simf` | 0.7.2 | 159.616 | 153.298 | 0.004 | fits | 0 | Rightmost16_8, Leftmost16_8, Verify | 530/530 passed |
| simplicityhl-std | `simf/tests/u64/math.simf` | 0.7.2 | 126.899 | 125.917 | 0.003 | fits | 0 | Eq8, Rightmost16_8, Leftmost16_8 | 530/530 passed |
| simplicityhl-std | `simf/tests/u64/mul_div.simf` | 0.7.2 | 478.103 | 478.816 | 0.012 | fits | 0 | Some1, Multiply64, FullAdd64 | 530/530 passed |
| simplicityhl-std | `simf/tests/u8/convert.simf` | 0.7.2 | 106.403 | 105.653 | 0.003 | fits | 0 | Some1, Verify, Rightmost16_8 | 530/530 passed |
| simplicityhl-std | `simf/tests/u8/math.simf` | 0.7.2 | 102.614 | 99.622 | 0.002 | fits | 0 | Rightmost16_8, Leftmost16_8, Eq8 | 530/530 passed |
| simplicityhl-std | `simf/tests/u8/mul_div.simf` | 0.7.2 | 18.919 | 18.349 | 0.000 | fits | 0 | Rightmost16_8, Leftmost16_8, Verify | 530/530 passed |
| simplicityhl-std | `simf/tests/utxo/asserts/amount.simf` | 0.7.2 | 168.846 | 157.454 | 0.004 | fits | 3 | Some1, Verify, Eq8 | 530/530 passed |
| simplicityhl-std | `simf/tests/utxo/asserts/asset_id.simf` | 0.7.2 | 174.784 | 172.438 | 0.004 | fits | 3 | Some1, Eq256, Verify | 530/530 passed |
| simplicityhl-std | `simf/tests/utxo/asserts/asset_id_with_amount.simf` | 0.7.2 | 349.192 | 347.795 | 0.009 | fits | 3 | Some1, Eq256, Verify | 530/530 passed |
| simplicityhl-std | `simf/tests/utxo/getters/amount.simf` | 0.7.2 | 136.906 | 126.105 | 0.003 | fits | 3 | Some1, Verify, Eq8 | 530/530 passed |
| simplicityhl-std | `simf/tests/utxo/getters/asset_id.simf` | 0.7.2 | 139.388 | 137.633 | 0.003 | fits | 3 | Some1, Eq256, Verify | 530/530 passed |
| simplicityhl-std | `simf/tests/utxo/getters/asset_id_with_amount.simf` | 0.7.2 | 248.874 | 248.393 | 0.006 | fits | 3 | Some1, Eq256, Verify | 530/530 passed |
| simplicityhl-std | `simf/tests/utxo/getters/script_hash.simf` | 0.7.2 | 37.123 | 36.788 | 0.001 | fits | 0 | Eq256, Eq8, Rightmost16_8 | 530/530 passed |
| smplx | `crates/simplex/tests/ui_simfs/dual_currency_deposit.simf` | 0.7.2 | 436.724 | 408.332 | 0.010 | fits | 6 | ConstWord, Verify, Eq256 | not run |
| smplx | `crates/simplex/tests/ui_simfs/either_with_single_witness.simf` | 0.7.2 | 1.502 | 1.502 | 0.000 | fits | 0 |  | not run |
| smplx | `crates/simplex/tests/ui_simfs/exotic_values.simf` | 0.7.2 | 1.102 | 1.102 | 0.000 | fits | 0 |  | not run |
| smplx | `crates/simplex/tests/ui_simfs/option_offer.simf` | 0.7.2 | 267.012 | 238.331 | 0.006 | fits | 2 | Eq256, Verify, ConstWord | not run |
| smplx | `crates/simplex/tests/ui_simfs/single_bit.simf` | 0.7.2 | 1.536 | 1.551 | 0.000 | fits | 0 | Eq1, Verify, Low1 | not run |
| smplx | `examples/basic/simf/p2pk.simf` | 0.7.2 | 55.248 | 55.569 | 0.001 | fits | 0 | Bip0340Verify, ConstWord, SigAllHash | not run |
| smplx | `fixtures/simf/dummy_panic.simf` | 0.7.2 | 1.059 | 1.085 | 0.000 | fits | 0 | Verify, Low1 | not run |
| smplx | `fixtures/simf/imports/multidep.simf` | 0.7.2 | 14.586 | 13.767 | 0.000 | fits | 0 | Leftmost64_32, Rightmost64_32, ConstWord | not run |
| smplx | `fixtures/simf/nested_sig.simf` | 0.7.2 | 66.148 | 66.469 | 0.002 | fits | 0 | Bip0340Verify, ConstWord, SigAllHash | not run |
| smplx | `fixtures/simf/p2pk.simf` | 0.7.2 | 52.112 | 52.433 | 0.001 | fits | 0 | Bip0340Verify, ConstWord, SigAllHash | not run |
| smplx | `fixtures/simf/sig_message.simf` | 0.7.2 | 88.469 | 88.889 | 0.002 | fits | 0 | Bip0340Verify, Sha256Ctx8Add32, ConstWord | not run |
| smplx | `fixtures/simf/tapleaf_check.simf` | 0.7.2 | 3.299 | 3.229 | 0.000 | fits | 0 | Eq256, TapleafHash, Verify | not run |
| simplicity-demo | `allowance-web/allowance_example/simf/allowance.simf` | 0.9.0 | 131.998 | 122.396 | 0.003 | fits | 3 | Bip0340Verify, Verify, ConstWord | 4/4 passed |
| simplicity-demo | `quickstart-cli/crates/simplicityhl-core/src/source_simf/last_will.simf` | 0.9.0 | 75.033 | 75.219 | 0.002 | fits | 1 | Bip0340Verify, ConstWord, Verify | 4/4 passed |
| simplicity-demo | `quickstart-cli/crates/simplicityhl-core/src/source_simf/p2pk.simf` | 0.9.0 | 58.508 | 58.829 | 0.001 | fits | 0 | Bip0340Verify, ConstWord, SigAllHash | 4/4 passed |
| price-oracle-research | `contracts/simf/account.simf` | 0.9.0 | 16.326 | 15.915 | 0.000 | fits | 1 | ConstWord, Eq256, Verify | not run |
| price-oracle-research | `contracts/simf/auth.simf` | 0.9.0 | 15,772.698 | 15,345.391 | 0.384 | deficit 12,882 | 4 | Some1, Eq256, BuildTaptweak | not run |
| price-oracle-research | `contracts/simf/tests/sdk/tick_test.simf` | 0.9.0 | 20.873 | 18.750 | 0.000 | fits | 1 | ConstWord, Eq256, Verify | not run |
| price-oracle-research | `contracts/simf/tests/sdk/tick_with_price_test.simf` | 0.9.0 | 276.484 | 258.163 | 0.006 | fits | 1 | BuildTaptweak, Bip0340Verify, ConstWord | not run |
| price-oracle-research | `contracts/simf/tests/sdk/voucher_script_test.simf` | 0.9.0 | 128.064 | 113.029 | 0.003 | fits | 0 | BuildTaptweak, Sha256Ctx8Add32, Sha256Ctx8Finalize | not run |
| price-oracle-research | `contracts/simf/tests/sdk/voucher_test.simf` | 0.9.0 | 255.938 | 237.662 | 0.006 | fits | 1 | BuildTaptweak, Bip0340Verify, ConstWord | not run |
| price-oracle-research | `contracts/simf/tests/storm_eye/network_auth_test.simf` | 0.9.0 | 604.551 | 605.591 | 0.015 | fits | 0 | Bip0340Verify, Sha256Block, ConstWord | not run |
| price-oracle-research | `contracts/simf/treasury.simf` | 0.9.0 | 14.702 | 14.291 | 0.000 | fits | 1 | ConstWord, Eq256, Verify | not run |
| price-oracle-research | `contracts/simf/voucher.simf` | 0.9.0 | 120.242 | 117.448 | 0.003 | fits | 4 | Bip0340Verify, Sha256Ctx8Finalize, Sha256Ctx8Add4 | not run |

Per repository (141 source files; library modules and generated copies are not programs):

| Repository | Files | Compiled | Distinct | Library modules | Generated copies | Compile errors |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| simplicity-contracts | 7 | 5 | 5 | 0 | 2 | 0 |
| simplicity-lending | 5 | 5 | 5 | 0 | 0 | 0 |
| simplicity-prediction-market | 3 | 1 | 1 | 1 | 1 | 0 |
| simplicity-native-multisig | 2 | 2 | 2 | 0 | 0 | 0 |
| simplicityhl-std | 75 | 39 | 39 | 36 | 0 | 0 |
| smplx | 20 | 17 | 12 | 3 | 0 | 0 |
| simplicity-demo | 12 | 11 | 3 | 0 | 1 | 0 |
| hello_simplicity | 2 | 1 | 0 | 0 | 1 | 0 |
| price-oracle-research | 15 | 9 | 9 | 6 | 0 | 0 |

## Track B: crypto verifiers

Each program checks a complete relation from its pinned spec against
primary-source vectors, and prints its static bound, candidate overlays and
ablations. "Fixed-stack" is the ASSUMPTION budget for that program's own
program and witness sizes.

| Program | Source | Vectors | Native bound (WU) | % `BUDGET_MAX` | Fits `BUDGET_MAX` | Fixed-stack |
| --- | --- | --- | ---: | ---: | --- | --- |
| `crypto-rsa-pss-2048-full` ([RsaPss2048.hs](../followup/src/JetDiscovery/Followup/RsaPss2048.hs)) | RFC 8017 §8.1.2, §9.1.2; Wycheproof `rsa_pss_2048_sha256_mgf1_32` | **99/99** (63 accept, 36 reject) | 204,091.755 | 5.10% | yes | 7,246 WU; deficit 196,846 |
| `crypto-bip340-batch-verify-4` ([Bip340Batch.hs](../followup/src/JetDiscovery/Followup/Bip340Batch.hs)) | BIP 340 Batch Verification; BIP 340 CSV | **15/15** (5 accept, 10 reject) | 3,783.409 | 0.095% | yes | 1,531 WU; deficit 2,252 |
| `crypto-falcon-512-core` ([FalconCore.hs](../followup/src/JetDiscovery/Followup/FalconCore.hs)) | Falcon v1.2 Alg. 16 steps 5–7; derived vectors (reference and NTT cross-checked against schoolbook) | **8/8** (4 accept, 4 reject; both sides of the bound) | 66,597.619 | 1.66% | yes | 48,305 WU; deficit 18,293 |

Kernels, measured for the ESTIMATE rows (exhaustive checks, no vectors of their
own): [GF(2^8)/GF(2^4) multiplication](../followup/src/JetDiscovery/Followup/GfKernels.hs)
([log](data/corpus-expansion/gf-kernels-smoke.txt)): all 65,536 GF(2^8) and
256 GF(2^4) products and the FIPS 197 §4.2 examples agree with the reference.

**RSA-PSS-2048.** The modulus N is a policy constant and e = 65537. The
witness carries the signature and, for each of the 17 modular
multiplications, the quotient. Each step checks a·b − q·N < N with no borrow
(`Arith.multiply word2048`, lowered to existing jets). EMSA-PSS is rebuilt from
the message and salt: H = SHA-256(0^64 ‖ mHash ‖ salt), MGF1 masks, the
top-bit rule, and the 0xbc trailer.
- One hinted modmul costs 11,928 WU, 6.5× less than the `div_mod` reduction
  FOLLOW-UP used for VT-Schnorr (77,698 WU). So the VT-Schnorr ESTIMATE was
  conservative by that factor, and it stays far over budget.
- Without the SHA-256 jets the program would cost 2.38M WU; with them,
  hashing is a small share and the modmuls dominate.
- RSA verification **fits** `BUDGET_MAX` (5.1%) with existing jets. It does
  not fit the fixed-stack budget, like every large-witness program.
- This also prices EIP-198 MODEXP (0x05) with a 17-bit exponent.
  [CROSS-ECOSYSTEM-INTERFACES.md](CROSS-ECOSYSTEM-INTERFACES.md) is a
  hash-pinned derived report, so its MODEXP row is not updated; this is the
  supplementary measurement it lacks.
- [Measure log](data/corpus-expansion/rsa-pss-2048-measure.txt),
  [vectors](data/corpus-expansion/rsa-pss-2048-vectors.txt). The 4 Wycheproof
  cases with a wrong-length signature are rejected before the program (they
  cannot be a 2048-bit witness), as RFC 8017 §8.1.2 step 1 requires.

**BIP 340 batch.** With u = 4 signatures, batching costs 3,783 WU against
220 WU for four separate `bip_0340_verify` calls: **17× more**. The existing
jets have one-term (`linear_combination_1`) or fixed-base (`generate`)
multiplication only, so the batch equation needs 7 separate `scale` calls.
The registered `signature_unpack` candidate matches (8 occurrences, 1 site)
and lowers it to 2,074 WU, still 9× the separate verifies. This is the
multi-scalar-multiplication gap that FOLLOW-UP's eprint pass flagged for
half-aggregated Schnorr, now measured: batching or aggregation only pays with
an n-term MSM jet. [Log](data/corpus-expansion/bip340-batch-smoke.txt).

**Falcon-512 core.** For one policy key h (NTT(h) is a policy constant), the
program computes s1 = c − s2·h in Z_12289[x]/(x^512+1) with a 512-point
negacyclic NTT, forward and inverse, 4,608 butterflies in all. It then checks
the centred squared norm of (s1, s2) against ⌊β²⌋ = 34,034,726. The vectors
are derived: pseudo-random short pairs, with c built by the schoolbook
product, accepting and rejecting just either side of the bound.
- It costs **66,598 WU (1.7%)**, about 5× the frozen 256-point ML-DSA NTT
  (13,237 WU). That matches 2× the points and 2× the transforms, plus the
  norm.
- Adding HashToPoint (SHAKE256) and decompression gives the ESTIMATE row:
  **Falcon-512 verification fits `BUDGET_MAX` at 4.2–4.5%** with existing jets.
- No registered candidate matches. The ring arithmetic is 32-bit add, subtract
  and multiply, then `div_mod`.
- Coefficients are 32-bit words, as in the frozen NTT. With 16-bit words, jet
  substitution of the transform did not finish (over 30 GB before the CMR).
  That is a tooling limit, not a cost difference.
- [Log](data/corpus-expansion/falcon-512-core-smoke.txt).

See [ESTIMATE rows](#estimate-rows) for ML-DSA-44, Falcon-512 full, UOV,
MAYO, Wesolowski, RSA accumulator, ECVRF, Bulletproofs and the Monero swap.

## Track C: Bitcoin and Lightning clients

| Program | Source | Vectors | Native bound (WU) | % `BUDGET_MAX` | Fits `BUDGET_MAX` | Fixed-stack |
| --- | --- | --- | ---: | ---: | --- | --- |
| `app-bolt3-shachain-justice-client` ([Bolt3Justice.hs](../followup/src/JetDiscovery/Followup/Bolt3Justice.hs)) | BOLT 3 Appendix D (shachain) and E (revocation key), vendored at `19146282` | **9/9** (5 accept, 4 reject) | 1,070.082 | 0.027% | yes | 3,502 WU; **fits** |

**BOLT 3 justice key.** From the shachain seed and index, the program:
1. derives the per-commitment secret: 48 conditional flip-bit-and-SHA-256
   steps, with I < 2^48 enforced;
2. computes its point with `generate`;
3. computes the revocation public key
   revocationbasepoint·SHA256(RB ‖ PCP) + PCP·SHA256(PCP ‖ RB) with one
   `linear_combination_1`;
4. checks it against the policy key, x-coordinate and parity.

The reference reproduces Appendix D's five seeds and Appendix E's key. The
cost varies slightly with the policy key's constant (7 instances,
1,070.073–1,070.082 WU); the table gives the maximum. It fits the fixed-stack budget with the whole derivation in script. The 48
compressions are cheap only because of the SHA-256 jets: without them the
program would cost 9.84M WU. No candidate matches. [Log](data/corpus-expansion/bolt3-justice-smoke.txt).

**BOLT 11 kernel.** [Bech32Kernel.hs](../followup/src/JetDiscovery/Followup/Bech32Kernel.hs)
is one bech32 checksum step (BIP 173 `polymod`). Folded over every BOLT 11
example invoice (15, vendored at `19146282`), it gives the bech32 constant 1,
and a one-character change is always detected. 18.817 WU per character, so
11.3k WU for the longest example (600 steps) on the checksum alone. Bech32 is
the dominant non-signature cost of a BOLT 11 client and has no jet.
[Log](data/corpus-expansion/bech32-kernel-smoke.txt).

BOLT 11, BOLT 7, BIP 324 and Taproot Assets are [ESTIMATE rows](#estimate-rows).
BOLT 7 has no test vectors in the spec, so its `channel_announcement` check is
estimated from the measured corpus ECDSA verifier.

## ESTIMATE rows

Computed by [corpus_expansion_estimates.py](../tools/corpus_expansion_estimates.py)
from measured building blocks only (corpus rows, the kernels above, jet
prices); the formula column states the counts. Data:
[estimates.tsv](data/corpus-expansion/estimates.tsv).

| Program | Kind | Low (WU) | High (WU) | % `BUDGET_MAX` (high) | Fits | Counts |
| --- | --- | ---: | ---: | ---: | --- | --- |
| ml-dsa-44-full | range | 268,337 | 274,481 | 6.9% | yes | 9 NTTs x 13237 + 5120 pointwise products x 12.9 + 10 Keccak permutations x 8097 + 1024 coefficient checks x 2..8 WU; expanded A and NTT(t1) as policy constants |
| ml-dsa-44-full (keccak_f1600 candidate) | range | 220,410 | 226,554 | 5.7% | yes | as above with Keccak at the what-if price (3305 per permutation) |
| falcon-512-full | range | 167,955 | 180,243 | 4.5% | yes | measured core 66598 + HashToPoint 11 Keccak permutations x 8097 + decompression 512 x 24 bit steps x 1..2 WU |
| uov-Ip (GF(256), n=119, m=45) | lower_bound | 11,922,800 | 11,922,800 | 298.1% | no | 7140 monomials x 35.37 + 321300 multiply-accumulates x 36.32; hashing and key handling excluded |
| uov-Ip (GF(256), n=119, m=45) (gf_mul candidate) | lower_bound | 504,255 | 504,255 | 12.6% | yes | same counts with the product as a Multiply8-priced jet: 0.604 and 1.556 per step |
| uov-Is (GF(16), n=160, m=64) | lower_bound | 14,409,693 | 14,409,693 | 360.2% | no | 12880 monomials x 10.61 + 824320 multiply-accumulates x 17.32; hashing and key handling excluded |
| uov-Is (GF(16), n=160, m=64) (gf_mul candidate) | lower_bound | 1,290,421 | 1,290,421 | 32.3% | yes | same counts with the product as a Multiply8-priced jet: 0.604 and 1.556 per step |
| mayo-1 | range | 54,244,432 | 66,434,192 | 1660.8% | no | 3132800 + up to 704000 GF(16) multiply-accumulates x 17.32; expanded public key as policy constants |
| mayo-1 (gf_mul candidate) | range | 4,874,637 | 5,970,061 | 149.2% | no | same counts at 1.556 per multiply-accumulate; still above BUDGET_MAX, so an m-lane vector jet is needed |
| wesolowski-vdf-full (2048-bit, 128-bit l) | range | 2,266,348 | 3,053,606 | 76.3% | yes | pi^l x^r: 128 squarings + 32 window products + 30 table entries (190) .. binary worst case (256) hinted modmuls x 11928; hash-to-prime certificate and r = 2^T mod l excluded (128-bit arithmetic) |
| rsa-accumulator-update (direct, 256-bit prime) | range | 3,984,001 | 6,107,211 | 152.7% | depends | A^x: 256 squarings + 64 window products + 14 table entries (334) .. binary worst case (512) x 11928 |
| rsa-accumulator-update (Wesolowski PoE) | range | 2,266,348 | 3,053,606 | 76.3% | yes | Q^l A^(x mod l) with a 128-bit l, as the VDF row |
| ecvrf-p256-sswu | range | 20,120,397 | 22,132,437 | 553.3% | no | 2 P-256 double-scalar multiplications at the cost of one ECDSA verify (10060198) each, +0..10% for SSWU, sqrt and hashing |
| ecvrf-p256-sswu (P-256 candidates) | range | 1,630,737 | 1,793,811 | 44.8% | yes | same with the registered P-256 candidates (815369 per ECDSA) |
| bulletproof-range-64 | lower_bound | 11,572 | 11,572 | 0.3% | yes | 147 scale + gej_add (73.548 + 3.0) + 384 scalar products + transcript; generators as policy constants |
| bulletproof-confidential-pool (2 outputs, aggregated) | lower_bound | 21,914 | 21,914 | 0.5% | yes | aggregated proof for 2 x 64-bit outputs: MSM of 4n + 2 log2(2n) + 7 points; balance check is gej additions |
| bitcoin-monero-complete-swap (cross-curve DLEQ) | lower_bound | 1,474,564,176 | 1,474,564,176 | 36863.6% | no | 252 bits x (2 secp256k1 linear combinations + 2 Ed25519 double-scalar multiplications at one Ed25519 verify each, 2925637) |
| bitcoin-monero-complete-swap (Ed25519 candidates) | lower_bound | 281,110,900 | 281,110,900 | 7027.7% | no | same with the registered Ed25519 candidates (557674 per verify) |
| app-bolt11-invoice-client | range | 11,395 | 24,470 | 0.6% | yes | bech32 step 18.8 x 600 (largest example) .. 1023 characters, + ECDSA recovery jets (~105) + up to 5 WU per character of tagged-field parsing |
| app-bolt7-funding-gossip-client (channel_announcement) | lower_bound | 987 | 987 | 0.0% | yes | 4 secp256k1 ECDSA verifies x 245 (corpus xchain-secp256k1-ecdsa) + 7 SHA-256 compressions (double hash of the message, P2WSH of the funding script); feature-bit parsing and the funding-tx lookup excluded |
| app-bip324-v2-packet-client (64-byte packet) | lower_bound | 29,661 | 29,661 | 0.7% | yes | 3 ChaCha20 blocks x 2259 (length key, Poly1305 key, data) + Poly1305 (22775, corpus bound) + ElligatorSwift decode (2 sqrt) + x-only ECDH (scale) + HKDF (~20 compressions) |
| app-taproot-assets-transfer-client (MS-SMT proof only) | lower_bound | 1,160 | 1,160 | 0.0% | yes | 256 levels x (2 compressions of a 72-byte node + sum overflow check ~3 WU); anchor tx, split commitment and TLV parsing excluded |

All rows are ESTIMATE. "lower_bound" rows leave out work their formula
names, so their true cost is higher. "depends" means the range straddles
`BUDGET_MAX`.

## Supplementary candidate table

How the new programs change each registered candidate's evidence, in the
style of [candidate-ranking.md](candidate-ranking.md). "Measured" means a
candidate overlay matched a sub-DAG of a built program. "ESTIMATE" means an
estimate row assumes the candidate at its frozen price. This table covers the original registry. The [current ranking](RANKING-IMPACT-ONLY.md) also tests the 17 additional frontends.

| Candidate (frozen rank, matched groups) | New programs matched (measured) | New WU saved (measured) | Used by ESTIMATE rows | Effect |
| --- | --- | ---: | --- | --- |
| `signature_unpack` (#20, 1 group) | `crypto-bip340-batch-verify-4` (8 occurrences, 1 site) | 1,709.616 | none | **Strengthened**: a second matched group, 8× the frozen saving (213.702 WU). The saving comes from unpacking each of the 4 signatures twice; a batch verifier written to unpack once would save about half. |
| `keccak_f1600` (#7, 12 groups) | none built | 0 | ML-DSA-44 full, Falcon-512 full (HashToPoint) | Supporting ESTIMATE only. Hashing is a small share of both, so it does not change their fit. |
| `p256_fe_multiply` (#1, 2 groups) | none built | 0 | ECVRF-P256-SSWU | ECVRF needs about 2× a P-256 ECDSA verify, so it fits only with the P-256 candidates, as `xchain-p256-ecdsa` already shows. |
| `ed25519_fe_multiply` (#4, 1 group) | none built | 0 | Monero cross-curve DLEQ | The swap stays far over budget even with it. |
| every other registered candidate | none: no overlay matched any of the 76 observed programs, RSA-PSS-2048 or BOLT 3 | 0 | | Neither strengthened nor weakened. |

**New candidate jets these programs reveal** (none is registered; prices are
ESTIMATE):

| Candidate | Evidence | ESTIMATE price | Effect |
| --- | --- | --- | --- |
| `gf256_mul` / `gf16_mul` (scalar small-field multiply, optionally fused with an add) | UOV and MAYO public-map evaluation: one GF(q) multiply-accumulate per monomial per equation | Shaped like `multiply_8`: 0.604 WU, or 1.556 WU fused with an XOR accumulate (stub measured in [gf-kernels-smoke.txt](data/corpus-expansion/gf-kernels-smoke.txt)) | uov-Ip (GF(256)) goes from 11,922,800 WU (3.0× `BUDGET_MAX`) to 504,255 WU (12.6%), so it **fits**. uov-Is (GF(16)) goes from 14,409,693 to 1,290,421 WU (32.3%), and also fits. MAYO-1 stays over budget. |
| `gf16_mac_lanes` (an m-lane GF(16) vector multiply-accumulate) | MAYO-1 still needs 4,874,637–5,970,061 WU with the scalar candidate | not estimated (no shape measured) | The only route found for MAYO within `BUDGET_MAX`. |
| `msm_n` (n-term multi-scalar multiplication on secp256k1) | BIP 340 batch (measured: 17× the separate verifies), Bulletproofs (ESTIMATE), FOLLOW-UP's half-aggregated Schnorr | not estimated (needs a C sketch) | Batching and aggregation only pay with it. Today every term is a separate `scale` (73.5 WU). |
| `bech32_polymod` (checksum over a run of 5-bit characters) | BOLT 11 invoices: 18.8 WU per character, 280–600 characters | not estimated | Removes the checksum share of a BOLT 11 client (up to 19k WU per invoice). |

RSA-PSS-2048 and the Wesolowski/RSA-accumulator ESTIMATEs would also use a
2048-bit modular multiply. That family (the u256/u512/modmul candidates)
belongs to another session and is not edited here. The demand evidence: 17 to
512 modmuls at 11.9k WU each, measured with existing jets.

## Dropped, and why

| Track | Item | Reason |
| --- | --- | --- |
| A | Authors' suites of `simplicity-prediction-market`, `price-oracle-research` and `hello_simplicity` | Their SDKs (simplex 0.1.1 and 0.3.0) have no matching local `smplx` tag, and installing the CLI from crates.io was not approved. Their programs are measured but have no vectors, so they are not counted as built. `smplx`'s own fixtures and the two other demo programs have no suite. |
| B | SQIsign | No primary operation count for verification is available offline (the round-2 spec PDFs are not vendored, and the isogeny arithmetic has no measured kernel to scale). Nothing to estimate without inventing counts. |
| B | HAWK | Same gap: verification works over Z[x]/(x^512+1) with a quadratic-form norm, but the spec is not vendored, so its operation counts cannot be pinned. The Falcon-512 core below is the nearest measured kernel. |
| C | `stateless-utxo-batch-proof` ([eprint 2021/340](https://eprint.iacr.org/2021/340)) | Full-text gate not cleared: eprint.iacr.org returns 403 to automated requests and there is no arXiv copy. |
| C | `delegated-watchtower-justice` ([2022/1300](https://eprint.iacr.org/2022/1300)) | Same. |
| C | `payment-tree-withdrawal` ([2020/1313](https://eprint.iacr.org/2020/1313)) | Same. |
| C | `sleepy-channel-settlement` ([2021/1445](https://eprint.iacr.org/2021/1445)) | Same. |
| C | `recursive-virtual-channel` ([2021/747](https://eprint.iacr.org/2021/747)) | Same. |
| C | `atomic-multi-channel-update` ([2022/317](https://eprint.iacr.org/2022/317)) | Same. |
| C | `compressed-channel-penalty` ([2022/1295](https://eprint.iacr.org/2022/1295)) | Same. |

The seven channel constructions stay at zero earned groups, as
`bitcoin-growth-scopes.tsv` already records. A person with a browser can
download the PDFs; the gate then needs an independence check before building.

## Reproduce

The published inventory is sufficient to regenerate the ranking. Repeating the raw measurements requires local source checkouts and patched compilers. The compile step writes the inventory and a local `observed-simf-programs.tsv` containing the bytecode.

All commands run from `jet-discovery/` after the usual `cabal build` (see
[METHOD.md](METHOD.md)). `P` stands for
`ghc -O1 -package-db dist-newstyle/packagedb/ghc-9.8.4 -package jet-discovery -ifollowup/src`,
run inside `nix-shell`.

```bash
# Track A: compile (patched simc per pinned SimplicityHL version), decode, measure
python3 tools/observed_simf_compile.py --simc-dir SIMC_DIR
P -o obs-measure tools/ObservedSimfMeasure.hs && ./obs-measure reports/data/observed-simf-programs.tsv > reports/data/observed-simf-measure.tsv
python3 tools/observed_simf_summary.py

# Track B/C programs and kernels: each prints its vectors, then cost and overlays
P -o rsa tools/RsaPss2048Smoke.hs && ./rsa measure && ./rsa vectors 0 1
P -o falcon tools/FalconCoreSmoke.hs && ./falcon
P -o batch tools/Bip340BatchSmoke.hs && ./batch
P -o bolt3 tools/Bolt3JusticeSmoke.hs && ./bolt3
P -o gf tools/GfKernelsSmoke.hs && ./gf
P -o bech32 tools/Bech32KernelSmoke.hs && ./bech32

# ESTIMATE rows
python3 tools/corpus_expansion_estimates.py
```

The logs these produced are under
[data/corpus-expansion/](data/corpus-expansion/). `./rsa vectors K M` runs
every M-th Wycheproof case from K (the run here used 12 shards; about two
minutes per case). The authors' suites ran with `simplex test` from the
`smplx` tag matching each repository's SDK, build output in a scratch
directory.

**Audit.** `tools/check_final_evidence.py --published-only` passes on this
branch. The local mode also needs the frozen run's checkpoint snapshots under
`dist-newstyle/jet-discovery-results/5e8dc436…/`. That is a gitignored cache,
present in no checkout on this machine, so the local mode stops at the first
snapshot. Nothing here touches the files either mode hashes.
