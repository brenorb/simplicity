# Program costs and combined overlay

[Ranking](../RANKING-IMPACT-ONLY.md) · [Program data](../data/impact/programs.tsv) · [Isolated bounds](../data/impact/candidate-impact.tsv)

Combined applies all matching candidates together. Costs and savings are estimated worst-case WU. Fit holds stack sizes fixed. A dash means no budget applies. Only score rows enter the ranking.

| Context | Counting groups |
| --- | --- |
| client | 9 |
| kernel | 42 |
| native_full_spend | 85 |
| native_full_verifier | 19 |
| observed_port | 76 |
| protocol_component | 22 |

## BN254 (14)

| Program | Scope | Role | Existing | Combined | Saved | Budget | Fit before → after |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `followup-eip196-bn254-ecadd` | protocol_component | score | 9,330.693 | 940.261 | 8,390.432 | 1554 | no → yes |
| `plain-ecadd` | protocol_component | score | 46,457.043 | 374.959 | 46,082.084 | — | — → — |
| `followup-eip196-bn254-ecmul` | protocol_component | score | 2,590,845.587 | 374,526.363 | 2,216,319.224 | 9363 | no → no |
| `plain-ecmul` | protocol_component | score | 22,199,664.332 | 256,778.246 | 21,942,886.086 | — | — → — |
| `bn254-pairing-0` | native_full_verifier | scale | 7.534 | 7.534 | 0.000 | — | — → — |
| `bn254-pairing-1` | native_full_verifier | score | 17,915,640.822 | 2,851,432.330 | 15,064,208.492 | — | — → — |
| `bn254-pairing-2` | native_full_verifier | scale | 27,067,892.156 | 4,238,831.640 | 22,829,060.516 | — | — → — |
| `bn254-pairing-3` | native_full_verifier | scale | 36,220,143.490 | 5,626,230.950 | 30,593,912.540 | — | — → — |
| `bn254-pairing-10` | native_full_verifier | scale | 100,285,902.828 | 15,338,026.120 | 84,947,876.708 | — | — → — |
| `unit-f12mul` | kernel | probe | 37,402.213 | 6,242.173 | 31,160.040 | — | — → — |
| `unit-f12sq` | kernel | probe | 26,863.300 | 4,603.732 | 22,259.568 | — | — → — |
| `unit-frob` | kernel | probe | 6,796.441 | 865.589 | 5,930.852 | — | — → — |
| `unit-powu` | kernel | probe | 2,668,478.423 | 447,064.127 | 2,221,414.296 | — | — → — |
| `unit-finalexp` | kernel | probe | 8,800,685.310 | 1,470,168.802 | 7,330,516.508 | — | — → — |

## RSA/VTS (3)

| Program | Scope | Role | Existing | Combined | Saved | Budget | Fit before → after |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `vts-modmul-1024` | kernel | score | 27,921.468 | 14,703.836 | 13,217.632 | — | — → — |
| `vts-modmul-2048` | kernel | score | 77,698.390 | 34,533.526 | 43,164.864 | — | — → — |
| `rsa-hinted-modmul` | kernel | score | 11,928.147 | 968.291 | 10,959.856 | — | — → — |

## SimplicityHL (76)

| Program | Scope | Role | Existing | Combined | Saved | Budget | Fit before → after |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `simf/simplicity-contracts/crates/contracts/simf/option_offer.simf` | observed_port | score | 240.907 | 240.907 | 0.000 | — | — → — |
| `simf/simplicity-contracts/crates/contracts/simf/options.simf` | observed_port | score | 2,164.304 | 2,164.304 | 0.000 | — | — → — |
| `simf/simplicity-contracts/crates/contracts/src/state_management/array_tr_storage/source_simf/array_tr_storage.simf` | observed_port | score | 625.212 | 625.212 | 0.000 | — | — → — |
| `simf/simplicity-contracts/crates/contracts/src/state_management/bytes32_tr_storage/source_simf/bytes32_tr_storage.simf` | observed_port | score | 343.067 | 343.067 | 0.000 | — | — → — |
| `simf/simplicity-contracts/crates/contracts/src/state_management/simple_storage/source_simf/simple_storage.simf` | observed_port | score | 150.478 | 150.478 | 0.000 | — | — → — |
| `simf/simplicity-lending/crates/contracts/simf/asset_auth.simf` | observed_port | score | 54.491 | 54.491 | 0.000 | — | — → — |
| `simf/simplicity-lending/crates/contracts/simf/asset_auth_vault.simf` | observed_port | score | 136.517 | 136.517 | 0.000 | — | — → — |
| `simf/simplicity-lending/crates/contracts/simf/issuance_factory.simf` | observed_port | score | 25,168.710 | 25,168.710 | 0.000 | — | — → — |
| `simf/simplicity-lending/crates/contracts/simf/lending.simf` | observed_port | score | 984.096 | 984.096 | 0.000 | — | — → — |
| `simf/simplicity-lending/crates/contracts/simf/script_auth.simf` | observed_port | score | 8.763 | 8.763 | 0.000 | — | — → — |
| `simf/simplicity-prediction-market/contracts/simf/prediction_price_tick.simf` | observed_port | score | 332.177 | 332.177 | 0.000 | — | — → — |
| `simf/simplicity-native-multisig/crates/contracts/simf/multisig_n_of_3.simf` | observed_port | score | 2,502,340.574 | 2,502,340.574 | 0.000 | — | — → — |
| `simf/simplicity-native-multisig/crates/contracts/simf/vote.simf` | observed_port | score | 6,398.085 | 6,398.085 | 0.000 | — | — → — |
| `simf/simplicityhl-std/simf/tests/asserts.simf` | observed_port | score | 186.976 | 186.976 | 0.000 | — | — → — |
| `simf/simplicityhl-std/simf/tests/binary.simf` | observed_port | score | 51.485 | 51.485 | 0.000 | — | — → — |
| `simf/simplicityhl-std/simf/tests/mock.simf` | observed_port | score | 0.100 | 0.100 | 0.000 | — | — → — |
| `simf/simplicityhl-std/simf/tests/op_return.simf` | observed_port | score | 14.565 | 14.565 | 0.000 | — | — → — |
| `simf/simplicityhl-std/simf/tests/secp256k1/operations.simf` | observed_port | score | 468.699 | 468.699 | 0.000 | — | — → — |
| `simf/simplicityhl-std/simf/tests/u1/convert.simf` | observed_port | score | 81.454 | 81.454 | 0.000 | — | — → — |
| `simf/simplicityhl-std/simf/tests/u128/bit.simf` | observed_port | score | 127.153 | 127.153 | 0.000 | — | — → — |
| `simf/simplicityhl-std/simf/tests/u128/comparison.simf` | observed_port | score | 49.037 | 49.037 | 0.000 | — | — → — |
| `simf/simplicityhl-std/simf/tests/u128/convert.simf` | observed_port | score | 312.669 | 312.669 | 0.000 | — | — → — |
| `simf/simplicityhl-std/simf/tests/u128/math/api.simf` | observed_port | score | 1,342.912 | 1,342.912 | 0.000 | — | — → — |
| `simf/simplicityhl-std/simf/tests/u128/math/primitives.simf` | observed_port | score | 1,208.114 | 1,208.114 | 0.000 | — | — → — |
| `simf/simplicityhl-std/simf/tests/u128/mul_div.simf` | observed_port | score | 2,900.034 | 2,900.034 | 0.000 | — | — → — |
| `simf/simplicityhl-std/simf/tests/u16/convert.simf` | observed_port | score | 90.695 | 90.695 | 0.000 | — | — → — |
| `simf/simplicityhl-std/simf/tests/u16/math.simf` | observed_port | score | 102.343 | 102.343 | 0.000 | — | — → — |
| `simf/simplicityhl-std/simf/tests/u16/mul_div.simf` | observed_port | score | 19.112 | 19.112 | 0.000 | — | — → — |
| `simf/simplicityhl-std/simf/tests/u256/bit.simf` | observed_port | score | 239.493 | 239.493 | 0.000 | — | — → — |
| `simf/simplicityhl-std/simf/tests/u256/comparison.simf` | observed_port | score | 123.217 | 123.217 | 0.000 | — | — → — |
| `simf/simplicityhl-std/simf/tests/u256/convert.simf` | observed_port | score | 704.653 | 704.653 | 0.000 | — | — → — |
| `simf/simplicityhl-std/simf/tests/u256/math/add.simf` | observed_port | score | 225.448 | 225.448 | 0.000 | — | — → — |
| `simf/simplicityhl-std/simf/tests/u256/math/api.simf` | observed_port | score | 7,077.134 | 7,077.134 | 0.000 | — | — → — |
| `simf/simplicityhl-std/simf/tests/u256/math/div.simf` | observed_port | score | 5,650.364 | 5,650.364 | 0.000 | — | — → — |
| `simf/simplicityhl-std/simf/tests/u256/math/sub_mul.simf` | observed_port | score | 1,884.806 | 1,884.806 | 0.000 | — | — → — |
| `simf/simplicityhl-std/simf/tests/u256/mul_div.simf` | observed_port | score | 3,340.810 | 3,340.810 | 0.000 | — | — → — |
| `simf/simplicityhl-std/simf/tests/u32/convert.simf` | observed_port | score | 117.801 | 117.801 | 0.000 | — | — → — |
| `simf/simplicityhl-std/simf/tests/u32/math.simf` | observed_port | score | 109.279 | 109.279 | 0.000 | — | — → — |
| `simf/simplicityhl-std/simf/tests/u32/mul_div.simf` | observed_port | score | 21.009 | 21.009 | 0.000 | — | — → — |
| `simf/simplicityhl-std/simf/tests/u64/convert.simf` | observed_port | score | 153.298 | 153.298 | 0.000 | — | — → — |
| `simf/simplicityhl-std/simf/tests/u64/math.simf` | observed_port | score | 125.917 | 125.917 | 0.000 | — | — → — |
| `simf/simplicityhl-std/simf/tests/u64/mul_div.simf` | observed_port | score | 478.816 | 478.816 | 0.000 | — | — → — |
| `simf/simplicityhl-std/simf/tests/u8/convert.simf` | observed_port | score | 105.653 | 105.653 | 0.000 | — | — → — |
| `simf/simplicityhl-std/simf/tests/u8/math.simf` | observed_port | score | 99.622 | 99.622 | 0.000 | — | — → — |
| `simf/simplicityhl-std/simf/tests/u8/mul_div.simf` | observed_port | score | 18.349 | 18.349 | 0.000 | — | — → — |
| `simf/simplicityhl-std/simf/tests/utxo/asserts/amount.simf` | observed_port | score | 157.454 | 157.454 | 0.000 | — | — → — |
| `simf/simplicityhl-std/simf/tests/utxo/asserts/asset_id.simf` | observed_port | score | 172.438 | 172.438 | 0.000 | — | — → — |
| `simf/simplicityhl-std/simf/tests/utxo/asserts/asset_id_with_amount.simf` | observed_port | score | 347.795 | 347.795 | 0.000 | — | — → — |
| `simf/simplicityhl-std/simf/tests/utxo/getters/amount.simf` | observed_port | score | 126.105 | 126.105 | 0.000 | — | — → — |
| `simf/simplicityhl-std/simf/tests/utxo/getters/asset_id.simf` | observed_port | score | 137.633 | 137.633 | 0.000 | — | — → — |
| `simf/simplicityhl-std/simf/tests/utxo/getters/asset_id_with_amount.simf` | observed_port | score | 248.393 | 248.393 | 0.000 | — | — → — |
| `simf/simplicityhl-std/simf/tests/utxo/getters/script_hash.simf` | observed_port | score | 36.788 | 36.788 | 0.000 | — | — → — |
| `simf/smplx/crates/simplex/tests/ui_simfs/dual_currency_deposit.simf` | observed_port | score | 408.332 | 408.332 | 0.000 | — | — → — |
| `simf/smplx/crates/simplex/tests/ui_simfs/either_with_single_witness.simf` | observed_port | score | 1.502 | 1.502 | 0.000 | — | — → — |
| `simf/smplx/crates/simplex/tests/ui_simfs/exotic_values.simf` | observed_port | score | 1.102 | 1.102 | 0.000 | — | — → — |
| `simf/smplx/crates/simplex/tests/ui_simfs/option_offer.simf` | observed_port | score | 238.331 | 238.331 | 0.000 | — | — → — |
| `simf/smplx/crates/simplex/tests/ui_simfs/single_bit.simf` | observed_port | score | 1.551 | 1.551 | 0.000 | — | — → — |
| `simf/smplx/examples/basic/simf/p2pk.simf` | observed_port | score | 55.569 | 55.569 | 0.000 | — | — → — |
| `simf/smplx/fixtures/simf/dummy_panic.simf` | observed_port | score | 1.085 | 1.085 | 0.000 | — | — → — |
| `simf/smplx/fixtures/simf/imports/multidep.simf` | observed_port | score | 13.767 | 13.767 | 0.000 | — | — → — |
| `simf/smplx/fixtures/simf/nested_sig.simf` | observed_port | score | 66.469 | 66.469 | 0.000 | — | — → — |
| `simf/smplx/fixtures/simf/p2pk.simf` | observed_port | score | 52.433 | 52.433 | 0.000 | — | — → — |
| `simf/smplx/fixtures/simf/sig_message.simf` | observed_port | score | 88.889 | 88.889 | 0.000 | — | — → — |
| `simf/smplx/fixtures/simf/tapleaf_check.simf` | observed_port | score | 3.229 | 3.229 | 0.000 | — | — → — |
| `simf/simplicity-demo/allowance-web/allowance_example/simf/allowance.simf` | observed_port | score | 122.396 | 122.396 | 0.000 | — | — → — |
| `simf/simplicity-demo/quickstart-cli/crates/simplicityhl-core/src/source_simf/last_will.simf` | observed_port | score | 75.219 | 75.219 | 0.000 | — | — → — |
| `simf/simplicity-demo/quickstart-cli/crates/simplicityhl-core/src/source_simf/p2pk.simf` | observed_port | score | 58.829 | 58.829 | 0.000 | — | — → — |
| `simf/price-oracle-research/contracts/simf/account.simf` | observed_port | score | 15.915 | 15.915 | 0.000 | — | — → — |
| `simf/price-oracle-research/contracts/simf/auth.simf` | observed_port | score | 15,345.391 | 15,345.391 | 0.000 | — | — → — |
| `simf/price-oracle-research/contracts/simf/tests/sdk/tick_test.simf` | observed_port | score | 18.750 | 18.750 | 0.000 | — | — → — |
| `simf/price-oracle-research/contracts/simf/tests/sdk/tick_with_price_test.simf` | observed_port | score | 258.163 | 258.163 | 0.000 | — | — → — |
| `simf/price-oracle-research/contracts/simf/tests/sdk/voucher_script_test.simf` | observed_port | score | 113.029 | 113.029 | 0.000 | — | — → — |
| `simf/price-oracle-research/contracts/simf/tests/sdk/voucher_test.simf` | observed_port | score | 237.662 | 237.662 | 0.000 | — | — → — |
| `simf/price-oracle-research/contracts/simf/tests/storm_eye/network_auth_test.simf` | observed_port | score | 605.591 | 605.591 | 0.000 | — | — → — |
| `simf/price-oracle-research/contracts/simf/treasury.simf` | observed_port | score | 14.291 | 14.291 | 0.000 | — | — → — |
| `simf/price-oracle-research/contracts/simf/voucher.simf` | observed_port | score | 117.448 | 117.448 | 0.000 | — | — → — |

## crypto/client (14)

| Program | Scope | Role | Existing | Combined | Saved | Budget | Fit before → after |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `bip340-batch-verification-4` | native_full_verifier | score | 3,783.409 | 1,855.025 | 1,928.384 | 1531 | no → no |
| `rsa-pss-2048-full` | native_full_verifier | score | 204,091.755 | 17,587.755 | 186,504.000 | 7246 | no → no |
| `falcon-512-verify-core` | protocol_component | score | 66,597.619 | 66,597.619 | 0.000 | 48305 | no → no |
| `app-bolt3-shachain-justice-client` | client | score | 1,070.082 | 1,070.082 | 0.000 | — | — → — |
| `followup-frost-secp256k1-transcript` | native_full_verifier | score | 3,830.371 | 3,092.029 | 738.342 | 2495 | no → no |
| `gf256_mul` | kernel | score | 45.448 | 45.448 | 0.000 | — | — → — |
| `gf256_mul_acc` | kernel | score | 46.384 | 46.384 | 0.000 | — | — → — |
| `gf16_mul` | kernel | score | 115.389 | 115.389 | 0.000 | — | — → — |
| `gf16_mul_acc` | kernel | score | 122.091 | 122.091 | 0.000 | — | — → — |
| `gf256_mul_table` | kernel | score | 35.230 | 35.230 | 0.000 | — | — → — |
| `gf256_mul_acc_table` | kernel | score | 36.166 | 36.166 | 0.000 | — | — → — |
| `gf16_mul_table` | kernel | score | 10.485 | 10.485 | 0.000 | — | — → — |
| `gf16_mul_acc_table` | kernel | score | 17.187 | 17.187 | 0.000 | — | — → — |
| `bech32_polymod_step` | kernel | score | 18.557 | 18.557 | 0.000 | — | — → — |

## field (41)

| Program | Scope | Role | Existing | Combined | Saved | Budget | Fit before → after |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `followup-bls12381-fp-multiply-montgomery` | kernel | probe | 1,318.845 | 73.357 | 1,245.488 | 1090 | no → yes |
| `followup-bls12381-fp-multiply-plain` | kernel | probe | 10,460.446 | 21.265 | 10,439.181 | 6470 | no → yes |
| `followup-bls12381-fr-multiply-montgomery` | kernel | probe | 383.436 | 32.984 | 350.452 | 733 | yes → yes |
| `followup-bls12381-fr-multiply-plain` | kernel | probe | 3,870.655 | 10.686 | 3,859.969 | 4639 | yes → yes |
| `followup-bls12381-fp2-multiply` | kernel | score | 4,487.592 | 258.395 | 4,229.197 | 1430 | no → yes |
| `followup-bls12381-fp2-multiply-Param` | kernel | score | 31,912.395 | 102.119 | 31,810.276 | — | — → — |
| `followup-bls12381-fp2-multiply-Specific` | kernel | score | 31,912.395 | 102.119 | 31,810.276 | — | — → — |
| `followup-bls12381-miller-double-step` | protocol_component | score | 160,986.668 | 9,329.221 | 151,657.447 | 4081 | no → no |
| `followup-bls12381-miller-double-step-Param` | protocol_component | score | 1,084,288.369 | 4,067.929 | 1,080,220.440 | — | — → — |
| `followup-bls12381-miller-double-step-Specific` | protocol_component | score | 1,084,288.369 | 4,067.929 | 1,080,220.440 | — | — → — |
| `followup-eip2537-bls12381-g1add` | protocol_component | score | 23,661.726 | 1,571.280 | 22,090.446 | 2004 | no → yes |
| `followup-eip2537-bls12381-g1add-Param` | protocol_component | score | 126,282.108 | 616.506 | 125,665.602 | — | — → — |
| `followup-eip2537-bls12381-g1add-Specific` | protocol_component | score | 126,282.108 | 616.506 | 125,665.602 | — | — → — |
| `followup-bn254-fp-multiply-crt` | kernel | probe | 77.906 | 23.214 | 54.692 | 550 | yes → yes |
| `followup-bn254-fp-multiply-montgomery` | kernel | probe | 383.436 | 32.984 | 350.452 | 733 | yes → yes |
| `bare/bls-fp-add/canonical` | kernel | score | 132.568 | 5.388 | 127.180 | — | — → — |
| `bare/bls-fp-mul/montgomery` | kernel | score | 1,177.769 | 52.909 | 1,124.860 | — | — → — |
| `bare/bls-fp-mul/param` | kernel | score | 10,319.370 | 0.817 | 10,318.553 | — | — → — |
| `bare/bls-fp-mul/specific` | kernel | score | 10,319.370 | 0.817 | 10,318.553 | — | — → — |
| `bare/bls-fp-sub/canonical` | kernel | score | 125.055 | 5.388 | 119.667 | — | — → — |
| `bare/bls-fp2-mul/montgomery` | kernel | probe | 4,200.188 | 212.247 | 3,987.941 | — | — → — |
| `bare/bls-fp2-mul/param` | kernel | probe | 31,624.991 | 55.971 | 31,569.020 | — | — → — |
| `bare/bls-fp2-mul/specific` | kernel | probe | 31,624.991 | 55.971 | 31,569.020 | — | — → — |
| `bare/bls-fr-add/canonical` | kernel | score | 61.264 | 3.044 | 58.220 | — | — → — |
| `bare/bls-fr-mul/montgomery` | kernel | score | 318.477 | 22.717 | 295.760 | — | — → — |
| `bare/bls-fr-mul/param` | kernel | score | 3,805.696 | 0.419 | 3,805.277 | — | — → — |
| `bare/bls-fr-mul/specific` | kernel | score | 3,805.696 | 0.419 | 3,805.277 | — | — → — |
| `bare/bls-fr-sub/canonical` | kernel | score | 56.823 | 3.044 | 53.779 | — | — → — |
| `bare/bls-g1add-eip2537/montgomery` | kernel | probe | 23,654.358 | 1,563.912 | 22,090.446 | — | — → — |
| `bare/bls-g1add-eip2537/param` | kernel | probe | 126,274.740 | 609.138 | 125,665.602 | — | — → — |
| `bare/bls-g1add-eip2537/specific` | kernel | probe | 126,274.740 | 609.138 | 125,665.602 | — | — → — |
| `bare/bls-miller-double-step/montgomery` | kernel | probe | 159,326.020 | 8,874.853 | 150,451.167 | — | — → — |
| `bare/bls-miller-double-step/param` | kernel | probe | 1,082,627.721 | 3,613.561 | 1,079,014.160 | — | — → — |
| `bare/bls-miller-double-step/specific` | kernel | probe | 1,082,627.721 | 3,613.561 | 1,079,014.160 | — | — → — |
| `bare/bn254-fp-add/canonical` | kernel | score | 61.264 | 3.044 | 58.220 | — | — → — |
| `bare/bn254-fp-mul/crt` | kernel | score | 12.947 | 12.947 | 0.000 | — | — → — |
| `bare/bn254-fp-mul/frozen-plain` | kernel | score | 3,802.336 | 0.419 | 3,801.917 | — | — → — |
| `bare/bn254-fp-mul/montgomery` | kernel | score | 318.477 | 22.717 | 295.760 | — | — → — |
| `bare/bn254-fp-mul/param` | kernel | score | 3,805.696 | 2.936 | 3,802.760 | — | — → — |
| `bare/bn254-fp-mul/specific` | kernel | score | 3,802.336 | 0.419 | 3,801.917 | — | — → — |
| `bare/bn254-fp-sub/canonical` | kernel | score | 56.823 | 3.044 | 53.779 | — | — → — |

## original (157)

| Program | Scope | Role | Existing | Combined | Saved | Budget | Fit before → after |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `baseline-p2pk-sigall` | native_full_spend | score | 54.348 | 54.348 | 0.000 | 226 | yes → yes |
| `bip348-csfs` | native_full_verifier | score | 408.282 | 87.927 | 320.355 | 775 | yes → yes |
| `bip348-csfs-32` | native_full_verifier | score | 51.769 | 51.769 | 0.000 | 252 | yes → yes |
| `bip119-ctv-exact` | protocol_component | score | 3,737.013 | 3,737.013 | 0.000 | 2775 | no → no |
| `bip119-ctv-native` | protocol_component | score | 37.720 | 37.720 | 0.000 | 242 | yes → yes |
| `bip446-templatehash-exact` | protocol_component | score | 1,937.968 | 1,937.968 | 0.000 | 1525 | no → no |
| `bip448-lnsymmetry-update` | native_full_spend | score | 1,988.048 | 1,988.048 | 0.000 | 1573 | no → no |
| `bip346-txhash` | protocol_component | score | 2,662.929 | 2,662.929 | 0.000 | 5206 | yes → yes |
| `bip347-op-cat` | protocol_component | score | 8,793.377 | 8,793.377 | 0.000 | 6449 | no → no |
| `bip118-apo` | native_full_spend | score | 88.451 | 88.451 | 0.000 | 353 | yes → yes |
| `bip349-internalkey` | native_full_spend | score | 54.216 | 54.216 | 0.000 | 194 | yes → yes |
| `bip442-paircommit` | kernel | score | 136.837 | 136.837 | 0.000 | 423 | yes → yes |
| `bip443-ccv-output` | protocol_component | score | 183.741 | 183.741 | 0.000 | 389 | yes → yes |
| `bip116-merklebranchverify` | protocol_component | score | 145.685 | 145.685 | 0.000 | 326 | yes → yes |
| `bip117-tail-call` | native_full_spend | score | 54.153 | 54.153 | 0.000 | 241 | yes → yes |
| `bip360-p2mr-output` | protocol_component | score | 50.266 | 50.266 | 0.000 | 255 | yes → yes |
| `bip441-bignum-modmul` | kernel | score | 3,838.308 | 14.866 | 3,823.442 | 4614 | yes → yes |
| `bip449-tweakadd` | kernel | score | 196.394 | 169.048 | 27.346 | 506 | yes → yes |
| `tluv-remove-leaf` | protocol_component | score | 193.342 | 193.342 | 0.000 | 459 | yes → yes |
| `app-htlc` | native_full_spend | score | 62.340 | 62.340 | 0.000 | 382 | yes → yes |
| `app-multisig-2of3` | native_full_spend | score | 165.825 | 165.825 | 0.000 | 413 | yes → yes |
| `app-vault` | native_full_spend | score | 130.351 | 130.351 | 0.000 | 498 | yes → yes |
| `app-dlc-cfd` | native_full_spend | score | 116.885 | 116.885 | 0.000 | 852 | yes → yes |
| `app-merkle-key` | native_full_spend | score | 242.966 | 176.886 | 66.080 | 940 | yes → yes |
| `xchain-ripemd160` | kernel | score | 2,469.559 | 14.139 | 2,455.420 | 5230 | yes → yes |
| `app-htlc-hash160` | native_full_spend | score | 2,546.490 | 91.070 | 2,455.420 | 5463 | yes → yes |
| `bip443-ccv-aggregate` | protocol_component | score | 345.320 | 345.320 | 0.000 | 1034 | yes → yes |
| `app-vault-batch-recover` | native_full_spend | score | 171.348 | 171.348 | 0.000 | 892 | yes → yes |
| `pq-shrincs-stateful` | native_full_verifier | score | 15,175.556 | 8,335.428 | 6,840.128 | 3933 | no → no |
| `pq-shrincs-stateless` | native_full_verifier | score | 198,670.811 | 20,607.261 | 178,063.550 | 23664 | no → yes |
| `pq-slh-dsa-sha2-128s` | native_full_verifier | score | 275,877.127 | 26,588.157 | 249,288.970 | 29787 | no → yes |
| `xchain-blake2s-compress` | kernel | score | 3,256.768 | 4.330 | 3,252.438 | 1976 | no → yes |
| `xchain-blake2b-compress` | kernel | score | 4,641.718 | 11.381 | 4,630.337 | 2171 | no → yes |
| `xchain-keccak256` | kernel | score | 5,775.502 | 24.296 | 5,751.206 | 2283 | no → yes |
| `xchain-p256-ecdsa` | native_full_verifier | score | 10,060,198.439 | 210,721.557 | 9,849,476.882 | 13272 | no → no |
| `xchain-sha512` | kernel | score | 5,454.166 | 17.797 | 5,436.369 | 3990 | no → yes |
| `xchain-ed25519` | native_full_verifier | score | 2,925,636.828 | 125,934.191 | 2,799,702.637 | 18820 | no → no |
| `stark-m31-mul` | kernel | score | 11.744 | 1.681 | 10.063 | 233 | yes → yes |
| `stark-m31-inv` | kernel | score | 697.571 | 83.728 | 613.843 | 319 | no → yes |
| `stark-qm31-mul` | kernel | score | 245.781 | 5.805 | 239.976 | 387 | yes → yes |
| `stark-fri-fold` | kernel | score | 346.899 | 66.671 | 280.228 | 487 | yes → yes |
| `app-symmetric-channel-state` | native_full_spend | score | 436.864 | 436.864 | 0.000 | 1033 | yes → yes |
| `app-refillable-withdrawal-budget` | native_full_spend | score | 362.614 | 362.614 | 0.000 | 967 | yes → yes |
| `app-owner-authenticated-storage` | native_full_spend | score | 331.494 | 331.494 | 0.000 | 568 | yes → yes |
| `app-merkle-sum-reserve-keeper` | native_full_spend | score | 351.250 | 351.250 | 0.000 | 860 | yes → yes |
| `app-noninteractive-fee-bump` | native_full_spend | score | 138.918 | 138.918 | 0.000 | 640 | yes → yes |
| `app-hodl-price-vault` | native_full_spend | score | 117.523 | 117.523 | 0.000 | 405 | yes → yes |
| `app-point-time-locked-payment` | native_full_spend | score | 153.863 | 126.517 | 27.346 | 702 | yes → yes |
| `app-payjoin-proposal-bounds` | native_full_spend | score | 159.211 | 159.211 | 0.000 | 664 | yes → yes |
| `app-assurance-crowdfunding` | native_full_spend | score | 269.746 | 269.746 | 0.000 | 941 | yes → yes |
| `app-payment-pool-merkle-exit` | native_full_spend | score | 442.566 | 426.046 | 16.520 | 804 | yes → yes |
| `app-payment-pool-funded-deposit` | native_full_spend | score | 372.067 | 355.547 | 16.520 | 725 | yes → yes |
| `app-payment-pool-internal-transfer` | native_full_spend | score | 522.699 | 489.659 | 33.040 | 968 | yes → yes |
| `app-merkle-distributor-bitmap` | native_full_spend | score | 408.583 | 400.323 | 8.260 | 1076 | yes → yes |
| `app-native-state-counter` | native_full_spend | score | 282.572 | 282.572 | 0.000 | 469 | yes → yes |
| `pq-lms-sha256-m32-h10` | native_full_verifier | score | 90,875.147 | 90,875.147 | 0.000 | 31342 | no → no |
| `app-perpetual-funding-settlement` | native_full_spend | score | 939.871 | 939.871 | 0.000 | 2440 | yes → yes |
| `app-median-oracle-settlement` | native_full_spend | score | 252.265 | 252.265 | 0.000 | 899 | yes → yes |
| `app-conditional-collateral-redemption` | native_full_spend | score | 923.487 | 923.487 | 0.000 | 2359 | yes → yes |
| `app-royalty-payment-splitter` | native_full_spend | score | 1,701.086 | 1,701.086 | 0.000 | 2202 | yes → yes |
| `xchain-uniswap-v3-tick-math` | kernel | score | 3,060.650 | 163.792 | 2,896.858 | 4597 | yes → yes |
| `xchain-curve-stableswap-invariant` | kernel | score | 514,052.014 | 4,790.704 | 509,261.310 | 5206 | no → yes |
| `xchain-fullmath-muldiv` | kernel | score | 3,813.287 | 17.191 | 3,796.096 | 4588 | yes → yes |
| `bip360-upstream-p2mr-output` | protocol_component | score | 110.087 | 110.087 | 0.000 | 501 | yes → yes |
| `pq-xmss-sha2-10-256` | native_full_verifier | score | 67,400.513 | 67,400.513 | 0.000 | 8789 | no → no |
| `app-lightning-to-local` | native_full_spend | score | 66.360 | 66.360 | 0.000 | 385 | yes → yes |
| `app-lightning-anchor` | native_full_spend | score | 59.915 | 59.915 | 0.000 | 333 | yes → yes |
| `app-lightning-received-htlc` | native_full_spend | score | 136.478 | 136.478 | 0.000 | 555 | yes → yes |
| `app-inheritance` | native_full_spend | score | 187.021 | 187.021 | 0.000 | 542 | yes → yes |
| `app-decaying-multisig` | native_full_spend | score | 192.550 | 192.550 | 0.000 | 657 | yes → yes |
| `app-statechain-recovery` | native_full_spend | score | 118.052 | 118.052 | 0.000 | 448 | yes → yes |
| `app-ark-unilateral-exit` | native_full_spend | score | 78.056 | 78.056 | 0.000 | 513 | yes → yes |
| `app-ark-forfeit` | native_full_spend | score | 127.526 | 127.526 | 0.000 | 544 | yes → yes |
| `app-coinpool-close` | native_full_spend | score | 205.496 | 205.496 | 0.000 | 851 | yes → yes |
| `app-dlc-enumerated` | native_full_spend | score | 79.727 | 79.727 | 0.000 | 650 | yes → yes |
| `app-arbitrated-escrow` | native_full_spend | score | 142.688 | 142.688 | 0.000 | 692 | yes → yes |
| `app-fidelity-bond` | native_full_spend | score | 60.902 | 60.902 | 0.000 | 320 | yes → yes |
| `app-reserve-preserving-spend` | native_full_spend | score | 71.909 | 71.909 | 0.000 | 418 | yes → yes |
| `app-babylon-unbonding` | native_full_spend | score | 254.287 | 254.287 | 0.000 | 787 | yes → yes |
| `app-babylon-slashing` | native_full_spend | score | 318.123 | 318.123 | 0.000 | 954 | yes → yes |
| `app-recurring-payment` | native_full_spend | score | 80.576 | 80.576 | 0.000 | 511 | yes → yes |
| `app-op-evict-complete` | native_full_spend | score | 495.451 | 413.413 | 82.038 | 1035 | yes → yes |
| `app-bip322-message-control-proof` | native_full_spend | score | 296.114 | 296.114 | 0.000 | 1043 | yes → yes |
| `app-bitcoin-spv-payment-receipt` | native_full_spend | score | 1,294.901 | 1,072.003 | 222.898 | 3614 | yes → yes |
| `app-silent-payment-output-covenant` | native_full_spend | score | 4,296.691 | 1,376.389 | 2,920.302 | 7494 | yes → yes |
| `app-reserve-ownership-and-sum` | client | score | 673.110 | 673.110 | 0.000 | — | — → — |
| `app-numeric-dlc-adaptor-cet` | client | score | 4,083.550 | 2,666.042 | 1,417.508 | — | — → — |
| `app-bolt12-invoice-authorization` | client | score | 2,668.522 | 1,875.488 | 793.034 | — | — → — |
| `app-ark-round-refresh` | client | score | 5,897.705 | 3,250.863 | 2,646.842 | — | — → — |
| `app-bip157-158-filter-query` | client | score | 199,955.368 | 199,955.368 | 0.000 | — | — → — |
| `app-bip152-compact-block-reconstruction` | client | score | 4,757.113 | 4,757.113 | 0.000 | — | — → — |
| `app-bip47-notification-payment-client` | client | score | 69,731.129 | 1,765.821 | 67,965.308 | — | — → — |
| `app-bip174-mixed-psbt-finalizer-extractor` | client | score | 5,679.600 | 3,664.964 | 2,014.636 | — | — → — |
| `app-bip32-public-hd-withdrawal` | native_full_spend | score | 22,481.299 | 653.785 | 21,827.514 | 5611 | no → yes |
| `crypto-siphash24` | kernel | score | 4,265.816 | 4,265.816 | 0.000 | 1089 | no → no |
| `crypto-chacha20-block` | kernel | score | 2,258.812 | 2,258.812 | 0.000 | 844 | no → no |
| `crypto-poly1305` | kernel | score | 22,775.359 | 12,713.919 | 10,061.440 | 3608 | no → no |
| `app-webauthn-counter-wallet` | native_full_spend | score | 10,063,358.661 | 213,881.779 | 9,849,476.882 | 19725 | no → no |
| `crypto-poseidon2-koalabear16` | kernel | score | 10,947.177 | 4,564.185 | 6,382.992 | 6723 | no → yes |
| `crypto-blake3-tree-hash` | kernel | score | 139,215.660 | 10,154.805 | 129,060.855 | 6756 | no → no |
| `crypto-shake256-xof` | kernel | score | 48,583.398 | 19,827.368 | 28,756.030 | 35673 | no → yes |
| `crypto-ml-dsa-ntt256` | kernel | score | 13,236.906 | 13,236.906 | 0.000 | 18072 | yes → yes |
| `op-civ-linked-input` | native_full_spend | score | 9.085 | 9.085 | 0.000 | 280 | yes → yes |
| `op-inout-amount-withdrawal-cap` | protocol_component | score | 9.011 | 9.011 | 0.000 | 232 | yes → yes |
| `draft64-signed-widening-multiply` | kernel | score | 20.824 | 20.824 | 0.000 | 300 | yes → yes |
| `stark-fibonacci-full` | native_full_verifier | score | 1,497,462.342 | 252,144.216 | 1,245,318.126 | 286745 | no → yes |
| `xchain-eip712-permit` | protocol_component | score | 24,042.559 | 752.094 | 23,290.465 | 6170 | no → yes |
| `xchain-wormhole-13-of-19` | native_full_verifier | score | 128,724.783 | 2,522.278 | 126,202.505 | 5955 | no → yes |
| `xchain-secp256k1-ecdsa` | native_full_verifier | score | 245.314 | 97.153 | 148.161 | 706 | yes → yes |
| `xchain-ecrecover` | native_full_verifier | score | 6,147.718 | 110.871 | 6,036.847 | 3734 | no → yes |
| `xchain-keccak-merkle-membership` | protocol_component | score | 23,783.769 | 778.945 | 23,004.824 | 3458 | no → yes |
| `app-tokenized-native-vault` | native_full_spend | score | 2,479.128 | 2,479.128 | 0.000 | 4496 | yes → yes |
| `app-asynchronous-vault-claims` | native_full_spend | score | 2,440.844 | 2,440.844 | 0.000 | 4994 | yes → yes |
| `app-ascending-auction-escrow` | native_full_spend | score | 754.767 | 754.767 | 0.000 | 2447 | yes → yes |
| `app-sealed-bid-auction-escrow` | native_full_spend | score | 6,910.538 | 1,131.986 | 5,778.552 | 6531 | no → yes |
| `app-squads-proposal-execution` | native_full_spend | score | 952.865 | 952.865 | 0.000 | 3475 | yes → yes |
| `app-cumulative-payment-splitter` | native_full_spend | score | 572.173 | 572.173 | 0.000 | 1156 | yes → yes |
| `app-sablier-cancelable-cliff-stream` | native_full_spend | score | 829.112 | 829.112 | 0.000 | 2251 | yes → yes |
| `app-uma-optimistic-bond-lifecycle` | native_full_spend | score | 731.599 | 731.599 | 0.000 | 2241 | yes → yes |
| `app-budgeted-quadratic-funding` | native_full_spend | score | 662.992 | 662.992 | 0.000 | 2230 | yes → yes |
| `app-oz-delegated-snapshot-governance` | native_full_spend | score | 1,190.217 | 1,190.217 | 0.000 | 3427 | yes → yes |
| `app-uniswap-v2-fee-on-pool` | native_full_spend | score | 157,358.814 | 157,358.814 | 0.000 | 4953 | no → no |
| `app-native-mutual-insurance` | native_full_spend | score | 878.718 | 878.718 | 0.000 | 2982 | yes → yes |
| `app-maker-clipper-partial-liquidation` | native_full_spend | score | 1,213.245 | 1,213.245 | 0.000 | 3612 | yes → yes |
| `app-permit2-bitmap-transfer` | native_full_spend | score | 37,217.352 | 2,369.783 | 34,847.569 | 10154 | no → yes |
| `app-compressed-asset-transfer` | native_full_spend | score | 48,300.329 | 2,290.681 | 46,009.648 | 6396 | no → yes |
| `app-vaa-bridge-replay-payout` | native_full_spend | score | 136,523.527 | 4,515.124 | 132,008.403 | 12721 | no → yes |
| `app-conditional-position-partitions` | native_full_spend | score | 4,138.384 | 4,138.384 | 0.000 | 9359 | yes → yes |
| `app-interest-accruing-loan-rollover` | native_full_spend | score | 5,554.868 | 5,554.868 | 0.000 | 5779 | yes → yes |
| `app-ocr-report-state-machine` | native_full_spend | score | 31,208.149 | 1,880.837 | 29,327.312 | 8566 | no → yes |
| `app-batch-limit-order-settlement` | native_full_spend | score | 7,328.241 | 7,328.241 | 0.000 | 8633 | yes → yes |
| `app-stableswap-pool-transition` | native_full_spend | score | 218,376.473 | 193,861.913 | 24,514.560 | 11996 | no → no |
| `app-weighted-pool-transition` | native_full_spend | score | 152,067.689 | 24,541.259 | 127,526.430 | 14104 | no → no |
| `app-proactive-market-maker-private-pool` | native_full_spend | score | 114,255.531 | 62,524.085 | 51,731.446 | 16220 | no → no |
| `app-lmsr-prediction-market` | native_full_spend | score | 17,404.636 | 14,130.272 | 3,274.364 | 16379 | no → yes |
| `app-pendle-term-market-transition` | native_full_spend | score | 150,583.704 | 75,357.431 | 75,226.273 | 16869 | no → no |
| `app-concentrated-pool-swap` | native_full_spend | score | 22,235.642 | 9,354.092 | 12,881.550 | 12694 | no → yes |
| `app-cryptoswap-transition` | native_full_spend | score | 37,834.493 | 37,834.493 | 0.000 | 13787 | no → no |
| `app-virtual-reserve-launch` | native_full_spend | score | 779.711 | 779.711 | 0.000 | 2587 | yes → yes |
| `app-lido-fifo-withdrawal-queue` | native_full_spend | score | 2,288.682 | 2,192.922 | 95.760 | 6242 | yes → yes |
| `eprint-lamport-transaction-signature` | native_full_verifier | score | 2,485.800 | 2,485.800 | 0.000 | 33940 | yes → yes |
| `eprint-bitvm-nand-dispute` | protocol_component | score | 32.778 | 32.778 | 0.000 | 525 | yes → yes |
| `eprint-bitvm-equivocation-slash` | protocol_component | score | 16.662 | 16.662 | 0.000 | 289 | yes → yes |
| `eprint-blind-schnorr-response` | protocol_component | score | 1,189.997 | 943.883 | 246.114 | 982 | no → yes |
| `eprint-frost-signature-share` | protocol_component | score | 587.039 | 313.579 | 273.460 | 866 | yes → yes |
| `app-fairswap-file-sale` | native_full_spend | score | 93,362.551 | 1,343.255 | 92,019.296 | 4206 | no → yes |
| `eprint-bn254-fp-multiply` | kernel | probe | 3,867.295 | 10.686 | 3,856.609 | 4627 | yes → yes |
| `eprint-bn254-fp2-multiply` | kernel | score | 11,821.680 | 87.985 | 11,733.695 | 4850 | no → yes |
| `xchain-uniswap-v2-amount-out` | kernel | score | 1,494.744 | 108.626 | 1,386.118 | 3283 | yes → yes |
| `eprint-adaptor-sig` | native_full_verifier | score | 407.577 | 216.155 | 191.422 | 849 | yes → yes |
| `eprint-musig2-keyagg` | protocol_component | score | 902.028 | 826.872 | 75.156 | 1030 | yes → yes |
| `eprint-ring-sig` | native_full_verifier | score | 1,246.504 | 891.006 | 355.498 | 1111 | no → yes |
| `eprint-dleq-cashu` | native_full_verifier | score | 635.639 | 416.871 | 218.768 | 845 | yes → yes |
| `ethsol-linear-vesting` | native_full_spend | score | 77.632 | 77.632 | 0.000 | 464 | yes → yes |
| `ethsol-dutch-auction` | native_full_spend | score | 45.666 | 45.666 | 0.000 | 569 | yes → yes |
| `ethsol-safe-allowance` | native_full_spend | score | 287.365 | 287.365 | 0.000 | 821 | yes → yes |
| `ethsol-lending-liquidation` | native_full_spend | score | 138.722 | 108.564 | 30.158 | 1007 | yes → yes |
