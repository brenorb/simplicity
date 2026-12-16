# Evidence by candidate family

[Ranking](../RANKING-IMPACT-ONLY.md) · [Every isolated cell](../data/impact/candidate-impact.tsv) · [Group ledger](../data/impact/selected.tsv)

Each row shows one program with one proposed jet. Before, after and savings use WU. Fit holds program and witness sizes fixed. A dash means no budget applies.

## 1. `full_add_256`

62 of 63 matches save WU. 1 programs newly fit their budget. [Score](../METHOD.md#impact-score) = 3 × 12,687,177.513 = 38,061,532.539.

| Reference → implementation when different | Frontend | Scope | Sites | Calls | Before | After | Saved | Weighted | Fit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `app-webauthn-counter-wallet` | full_add_256 | native_full_spend | 1 | 297807 | 10,063,358.661 | 4,506,280.041 | 5,557,078.620 | 5,557,078.620 | no → no |
| `bn254-pairing-1` | full_add_256 | native_full_verifier | 1 | 382616 | 17,915,640.822 | 10,776,026.262 | 7,139,614.560 | 3,569,807.280 | — → — |
| `xchain-p256-ecdsa` | full_add_256 | native_full_verifier | 1 | 297807 | 10,060,198.439 | 4,503,119.819 | 5,557,078.620 | 2,778,539.310 | no → no |
| `xchain-ed25519` | full_add_256 | native_full_verifier | 1 | 54797 | 2,925,636.828 | 1,903,124.808 | 1,022,512.020 | 511,256.010 | no → no |
| `followup-eip196-bn254-ecmul` | full_add_256 | protocol_component | 1 | 39485 | 2,590,845.587 | 1,854,055.487 | 736,790.100 | 184,197.525 | no → no |
| `app-proactive-market-maker-private-pool` | full_add_256 | native_full_spend | 1 | 1857 | 114,255.531 | 79,603.911 | 34,651.620 | 34,651.620 | no → no |
| `app-weighted-pool-transition` | full_add_256 | native_full_spend | 1 | 672 | 152,067.689 | 139,528.169 | 12,539.520 | 12,539.520 | no → no |
| `app-pendle-term-market-transition` | full_add_256 | native_full_spend | 1 | 469 | 150,583.704 | 141,832.164 | 8,751.540 | 8,751.540 | no → no |
| `xchain-curve-stableswap-invariant` | full_add_256 | kernel | 1 | 4613 | 514,052.014 | 427,973.434 | 86,078.580 | 8,607.858 | no → no |
| `followup-bls12381-miller-double-step` | full_add_256 | protocol_component | 1 | 1838 | 160,986.668 | 126,689.588 | 34,297.080 | 8,574.270 | no → no |
| `rsa-pss-2048-full` | full_add_256 | native_full_verifier | 1 | 416 | 204,091.755 | 196,329.195 | 7,762.560 | 3,881.280 | no → no |
| `vts-modmul-2048` | full_add_256 | kernel | 1 | 752 | 77,698.390 | 63,666.070 | 14,032.320 | 1,403.232 | — → — |
| `app-concentrated-pool-swap` | full_add_256 | native_full_spend | 1 | 70 | 22,235.642 | 20,929.442 | 1,306.200 | 1,306.200 | no → no |
| `app-lmsr-prediction-market` | full_add_256 | native_full_spend | 1 | 47 | 17,404.636 | 16,527.616 | 877.020 | 877.020 | no → no |
| `followup-eip2537-bls12381-g1add` | full_add_256 | protocol_component | 1 | 168 | 23,661.726 | 20,526.846 | 3,134.880 | 783.720 | no → no |
| `app-vaa-bridge-replay-payout` | full_add_256 | native_full_spend | 1 | 40 | 136,523.527 | 135,777.127 | 746.400 | 746.400 | no → no |
| `vts-modmul-1024` | full_add_256 | kernel | 1 | 296 | 27,921.468 | 22,398.108 | 5,523.360 | 552.336 | — → — |
| `followup-eip196-bn254-ecadd` | full_add_256 | protocol_component | 1 | 98 | 9,330.693 | 7,502.013 | 1,828.680 | 457.170 | no → no |
| `xchain-wormhole-13-of-19` | full_add_256 | native_full_verifier | 1 | 38 | 128,724.783 | 128,015.703 | 709.080 | 354.540 | no → no |
| `app-silent-payment-output-covenant` | full_add_256 | native_full_spend | 1 | 17 | 4,296.691 | 3,979.471 | 317.220 | 317.220 | yes → yes |
| `followup-frost-secp256k1-transcript` | full_add_256 | native_full_verifier | 1 | 27 | 3,830.371 | 3,326.551 | 503.820 | 251.910 | no → no |
| `crypto-poly1305` | full_add_256 | kernel | 1 | 128 | 22,775.359 | 20,386.879 | 2,388.480 | 238.848 | no → no |
| `bip340-batch-verification-4` | full_add_256 | native_full_verifier | 1 | 24 | 3,783.409 | 3,335.569 | 447.840 | 223.920 | no → no |
| `eprint-bn254-fp2-multiply` | full_add_256 | kernel | 1 | 116 | 11,821.680 | 9,657.120 | 2,164.560 | 216.456 | no → no |
| `app-bitcoin-spv-payment-receipt` | full_add_256 | native_full_spend | 1 | 8 | 1,294.901 | 1,145.621 | 149.280 | 149.280 | yes → yes |
| `app-bip174-mixed-psbt-finalizer-extractor` | full_add_256 | client | 1 | 68 | 5,679.600 | 4,410.720 | 1,268.880 | 126.888 | — → — |
| `eprint-ring-sig` | full_add_256 | native_full_verifier | 1 | 13 | 1,246.504 | 1,003.924 | 242.580 | 121.290 | no → yes |
| `app-numeric-dlc-adaptor-cet` | full_add_256 | client | 1 | 49 | 4,083.550 | 3,169.210 | 914.340 | 91.434 | — → — |
| `followup-bls12381-fp2-multiply` | full_add_256 | kernel | 1 | 46 | 4,487.592 | 3,629.232 | 858.360 | 85.836 | no → no |
| `app-permit2-bitmap-transfer` | full_add_256 | native_full_spend | 1 | 4 | 37,217.352 | 37,142.712 | 74.640 | 74.640 | no → no |
| `app-ocr-report-state-machine` | full_add_256 | native_full_spend | 1 | 4 | 31,208.149 | 31,133.509 | 74.640 | 74.640 | no → no |
| `eprint-dleq-cashu` | full_add_256 | native_full_verifier | 1 | 8 | 635.639 | 486.359 | 149.280 | 74.640 | yes → yes |
| `bip441-bignum-modmul` | full_add_256 | kernel | 1 | 35 | 3,838.308 | 3,185.208 | 653.100 | 65.310 | yes → yes |
| `eprint-adaptor-sig` | full_add_256 | native_full_verifier | 1 | 7 | 407.577 | 276.957 | 130.620 | 65.310 | yes → yes |
| `xchain-fullmath-muldiv` | full_add_256 | kernel | 1 | 34 | 3,813.287 | 3,178.847 | 634.440 | 63.444 | yes → yes |
| `app-op-evict-complete` | full_add_256 | native_full_spend | 1 | 3 | 495.451 | 439.471 | 55.980 | 55.980 | yes → yes |
| `app-bip32-public-hd-withdrawal` | full_add_256 | native_full_spend | 1 | 3 | 22,481.299 | 22,425.319 | 55.980 | 55.980 | no → no |
| `app-bolt12-invoice-authorization` | full_add_256 | client | 1 | 29 | 2,668.522 | 2,127.382 | 541.140 | 54.114 | — → — |
| `eprint-frost-signature-share` | full_add_256 | protocol_component | 1 | 10 | 587.039 | 400.439 | 186.600 | 46.650 | yes → yes |
| `rsa-hinted-modmul` | full_add_256 | kernel | 1 | 24 | 11,928.147 | 11,480.307 | 447.840 | 44.784 | — → — |
| `eprint-blind-schnorr-response` | full_add_256 | protocol_component | 1 | 9 | 1,189.997 | 1,022.057 | 167.940 | 41.985 | no → no |
| `xchain-secp256k1-ecdsa` | full_add_256 | native_full_verifier | 1 | 4 | 245.314 | 170.674 | 74.640 | 37.320 | yes → yes |
| `bip348-csfs` | full_add_256 | native_full_verifier | 1 | 3 | 408.282 | 352.302 | 55.980 | 27.990 | yes → yes |
| `app-point-time-locked-payment` | full_add_256 | native_full_spend | 1 | 1 | 153.863 | 135.203 | 18.660 | 18.660 | yes → yes |
| `app-bip47-notification-payment-client` | full_add_256 | client | 1 | 10 | 69,731.129 | 69,544.529 | 186.600 | 18.660 | — → — |
| `xchain-ecrecover` | full_add_256 | native_full_verifier | 1 | 2 | 6,147.718 | 6,110.398 | 37.320 | 18.660 | no → no |
| `app-sealed-bid-auction-escrow` | full_add_256 | native_full_spend | 1 | 1 | 6,910.538 | 6,891.878 | 18.660 | 18.660 | no → no |
| `ethsol-lending-liquidation` | full_add_256 | native_full_spend | 1 | 1 | 138.722 | 120.062 | 18.660 | 18.660 | yes → yes |
| `xchain-uniswap-v3-tick-math` | full_add_256 | kernel | 1 | 8 | 3,060.650 | 2,911.370 | 149.280 | 14.928 | yes → yes |
| `eprint-musig2-keyagg` | full_add_256 | protocol_component | 1 | 3 | 902.028 | 846.048 | 55.980 | 13.995 | yes → yes |
| `app-ark-round-refresh` | full_add_256 | client | 1 | 7 | 5,897.705 | 5,767.085 | 130.620 | 13.062 | — → — |
| `xchain-uniswap-v2-amount-out` | full_add_256 | kernel | 1 | 7 | 1,494.744 | 1,364.124 | 130.620 | 13.062 | yes → yes |
| `bare/bls-fp-mul/montgomery` | full_add_256 | kernel | 1 | 6 | 1,177.769 | 1,065.809 | 111.960 | 11.196 | — → — |
| `xchain-eip712-permit` | full_add_256 | protocol_component | 1 | 2 | 24,042.559 | 24,005.239 | 37.320 | 9.330 | no → no |
| `bare/bls-fp-add/canonical` | full_add_256 | kernel | 1 | 4 | 132.568 | 57.928 | 74.640 | 7.464 | — → — |
| `bare/bls-fp-sub/canonical` | full_add_256 | kernel | 1 | 4 | 125.055 | 50.415 | 74.640 | 7.464 | — → — |
| `bare/bls-fr-mul/montgomery` | full_add_256 | kernel | 1 | 3 | 318.477 | 262.497 | 55.980 | 5.598 | — → — |
| `bare/bls-fr-add/canonical` | full_add_256 | kernel | 1 | 2 | 61.264 | 23.944 | 37.320 | 3.732 | — → — |
| `bare/bls-fr-sub/canonical` | full_add_256 | kernel | 1 | 2 | 56.823 | 19.503 | 37.320 | 3.732 | — → — |
| `bare/bn254-fp-add/canonical` | full_add_256 | kernel | 1 | 2 | 61.264 | 23.944 | 37.320 | 3.732 | — → — |
| `bare/bn254-fp-sub/canonical` | full_add_256 | kernel | 1 | 2 | 56.823 | 19.503 | 37.320 | 3.732 | — → — |
| `bip449-tweakadd` | full_add_256 | kernel | 1 | 1 | 196.394 | 177.734 | 18.660 | 1.866 | yes → yes |

## 2. `full_subtract_256`

54 of 59 matches save WU. 2 programs newly fit their budget. [Score](../METHOD.md#impact-score) = 3 × 10,034,748.9536 = 30,104,246.8608.

| Reference → implementation when different | Frontend | Scope | Sites | Calls | Before | After | Saved | Weighted | Fit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `app-webauthn-counter-wallet` | full_subtract_256 | native_full_spend | 1 | 196800 | 10,063,358.661 | 5,133,125.061 | 4,930,233.600 | 4,930,233.600 | no → no |
| `xchain-p256-ecdsa` | full_subtract_256 | native_full_verifier | 1 | 196800 | 10,060,198.439 | 5,129,964.839 | 4,930,233.600 | 2,465,116.800 | no → no |
| `bn254-pairing-1` | full_subtract_256 | native_full_verifier | 1 | 177319 | 17,915,640.822 | 13,473,445.234 | 4,442,195.588 | 2,221,097.794 | — → — |
| `xchain-ed25519` | full_subtract_256 | native_full_verifier | 1 | 21561 | 2,925,636.828 | 2,385,490.656 | 540,146.172 | 270,073.086 | no → no |
| `followup-eip196-bn254-ecmul` | full_subtract_256 | protocol_component | 1 | 16918 | 2,590,845.587 | 2,167,015.851 | 423,829.736 | 105,957.434 | no → no |
| `app-proactive-market-maker-private-pool` | full_subtract_256 | native_full_spend | 1 | 795 | 114,255.531 | 94,339.191 | 19,916.340 | 19,916.340 | no → no |
| `app-weighted-pool-transition` | full_subtract_256 | native_full_spend | 1 | 288 | 152,067.689 | 144,852.713 | 7,214.976 | 7,214.976 | no → no |
| `app-pendle-term-market-transition` | full_subtract_256 | native_full_spend | 1 | 201 | 150,583.704 | 145,548.252 | 5,035.452 | 5,035.452 | no → no |
| `xchain-curve-stableswap-invariant` | full_subtract_256 | kernel | 1 | 1667 | 514,052.014 | 472,290.330 | 41,761.684 | 4,176.168 | no → no |
| `app-vaa-bridge-replay-payout` | full_subtract_256 | native_full_spend | 1 | 40 | 136,523.527 | 135,521.447 | 1,002.080 | 1,002.080 | no → no |
| `app-concentrated-pool-swap` | full_subtract_256 | native_full_spend | 1 | 30 | 22,235.642 | 21,484.082 | 751.560 | 751.560 | no → no |
| `xchain-wormhole-13-of-19` | full_subtract_256 | native_full_verifier | 1 | 38 | 128,724.783 | 127,772.807 | 951.976 | 475.988 | no → no |
| `app-silent-payment-output-covenant` | full_subtract_256 | native_full_spend | 1 | 17 | 4,296.691 | 3,870.807 | 425.884 | 425.884 | yes → yes |
| `followup-frost-secp256k1-transcript` | full_subtract_256 | native_full_verifier | 1 | 27 | 3,830.371 | 3,153.967 | 676.404 | 338.202 | no → no |
| `bip340-batch-verification-4` | full_subtract_256 | native_full_verifier | 1 | 24 | 3,783.409 | 3,182.161 | 601.248 | 300.624 | no → no |
| `vts-modmul-2048` | full_subtract_256 | kernel | 1 | 96 | 77,698.390 | 75,293.398 | 2,404.992 | 240.499 | — → — |
| `followup-eip196-bn254-ecadd` | full_subtract_256 | protocol_component | 1 | 38 | 9,330.693 | 8,378.717 | 951.976 | 237.994 | no → no |
| `app-bitcoin-spv-payment-receipt` | full_subtract_256 | native_full_spend | 1 | 8 | 1,294.901 | 1,094.485 | 200.416 | 200.416 | yes → yes |
| `app-bip174-mixed-psbt-finalizer-extractor` | full_subtract_256 | client | 1 | 68 | 5,679.600 | 3,976.064 | 1,703.536 | 170.354 | — → — |
| `eprint-ring-sig` | full_subtract_256 | native_full_verifier | 1 | 13 | 1,246.504 | 920.828 | 325.676 | 162.838 | no → yes |
| `app-numeric-dlc-adaptor-cet` | full_subtract_256 | client | 1 | 49 | 4,083.550 | 2,856.002 | 1,227.548 | 122.755 | — → — |
| `vts-modmul-1024` | full_subtract_256 | kernel | 1 | 48 | 27,921.468 | 26,718.972 | 1,202.496 | 120.250 | — → — |
| `eprint-bn254-fp2-multiply` | full_subtract_256 | kernel | 1 | 45 | 11,821.680 | 10,694.340 | 1,127.340 | 112.734 | no → no |
| `app-permit2-bitmap-transfer` | full_subtract_256 | native_full_spend | 1 | 4 | 37,217.352 | 37,117.144 | 100.208 | 100.208 | no → no |
| `app-ocr-report-state-machine` | full_subtract_256 | native_full_spend | 1 | 4 | 31,208.149 | 31,107.941 | 100.208 | 100.208 | no → no |
| `app-lmsr-prediction-market` | full_subtract_256 | native_full_spend | 1 | 4 | 17,404.636 | 17,304.428 | 100.208 | 100.208 | no → no |
| `eprint-dleq-cashu` | full_subtract_256 | native_full_verifier | 1 | 8 | 635.639 | 435.223 | 200.416 | 100.208 | yes → yes |
| `eprint-adaptor-sig` | full_subtract_256 | native_full_verifier | 1 | 7 | 407.577 | 232.213 | 175.364 | 87.682 | yes → yes |
| `crypto-poly1305` | full_subtract_256 | kernel | 1 | 32 | 22,775.359 | 21,973.695 | 801.664 | 80.166 | no → no |
| `app-op-evict-complete` | full_subtract_256 | native_full_spend | 1 | 3 | 495.451 | 420.295 | 75.156 | 75.156 | yes → yes |
| `app-bip32-public-hd-withdrawal` | full_subtract_256 | native_full_spend | 1 | 3 | 22,481.299 | 22,406.143 | 75.156 | 75.156 | no → no |
| `app-bolt12-invoice-authorization` | full_subtract_256 | client | 1 | 29 | 2,668.522 | 1,942.014 | 726.508 | 72.651 | — → — |
| `eprint-frost-signature-share` | full_subtract_256 | protocol_component | 1 | 10 | 587.039 | 336.519 | 250.520 | 62.630 | yes → yes |
| `eprint-blind-schnorr-response` | full_subtract_256 | protocol_component | 1 | 9 | 1,189.997 | 964.529 | 225.468 | 56.367 | no → yes |
| `xchain-secp256k1-ecdsa` | full_subtract_256 | native_full_verifier | 1 | 4 | 245.314 | 145.106 | 100.208 | 50.104 | yes → yes |
| `bip348-csfs` | full_subtract_256 | native_full_verifier | 1 | 3 | 408.282 | 333.126 | 75.156 | 37.578 | yes → yes |
| `bip441-bignum-modmul` | full_subtract_256 | kernel | 1 | 13 | 3,838.308 | 3,512.632 | 325.676 | 32.568 | yes → yes |
| `xchain-fullmath-muldiv` | full_subtract_256 | kernel | 1 | 12 | 3,813.287 | 3,512.663 | 300.624 | 30.062 | yes → yes |
| `app-point-time-locked-payment` | full_subtract_256 | native_full_spend | 1 | 1 | 153.863 | 128.811 | 25.052 | 25.052 | yes → yes |
| `app-bip47-notification-payment-client` | full_subtract_256 | client | 1 | 10 | 69,731.129 | 69,480.609 | 250.520 | 25.052 | — → — |
| `xchain-ecrecover` | full_subtract_256 | native_full_verifier | 1 | 2 | 6,147.718 | 6,097.614 | 50.104 | 25.052 | no → no |
| `app-sealed-bid-auction-escrow` | full_subtract_256 | native_full_spend | 1 | 1 | 6,910.538 | 6,885.486 | 25.052 | 25.052 | no → no |
| `ethsol-lending-liquidation` | full_subtract_256 | native_full_spend | 1 | 1 | 138.722 | 113.670 | 25.052 | 25.052 | yes → yes |
| `eprint-musig2-keyagg` | full_subtract_256 | protocol_component | 1 | 3 | 902.028 | 826.872 | 75.156 | 18.789 | yes → yes |
| `app-ark-round-refresh` | full_subtract_256 | client | 1 | 7 | 5,897.705 | 5,722.341 | 175.364 | 17.536 | — → — |
| `xchain-eip712-permit` | full_subtract_256 | protocol_component | 1 | 2 | 24,042.559 | 23,992.455 | 50.104 | 12.526 | no → no |
| `xchain-uniswap-v3-tick-math` | full_subtract_256 | kernel | 1 | 3 | 3,060.650 | 2,985.494 | 75.156 | 7.516 | yes → yes |
| `xchain-uniswap-v2-amount-out` | full_subtract_256 | kernel | 1 | 3 | 1,494.744 | 1,419.588 | 75.156 | 7.516 | yes → yes |
| `bip449-tweakadd` | full_subtract_256 | kernel | 1 | 1 | 196.394 | 171.342 | 25.052 | 2.505 | yes → yes |
| `bare/bls-fr-add/canonical` | full_subtract_256 | kernel | 1 | 1 | 61.264 | 36.212 | 25.052 | 2.505 | — → — |
| `bare/bls-fr-mul/montgomery` | full_subtract_256 | kernel | 1 | 1 | 318.477 | 293.425 | 25.052 | 2.505 | — → — |
| `bare/bls-fr-sub/canonical` | full_subtract_256 | kernel | 1 | 1 | 56.823 | 31.771 | 25.052 | 2.505 | — → — |
| `bare/bn254-fp-add/canonical` | full_subtract_256 | kernel | 1 | 1 | 61.264 | 36.212 | 25.052 | 2.505 | — → — |
| `bare/bn254-fp-sub/canonical` | full_subtract_256 | kernel | 1 | 1 | 56.823 | 31.771 | 25.052 | 2.505 | — → — |

## 3. `p256_fe_multiply`

2 of 2 matches save WU. 0 programs newly fit their budget. [Score](../METHOD.md#impact-score) = 2 × 13,850,176.404 = 27,700,352.808.

| Reference → implementation when different | Frontend | Scope | Sites | Calls | Before | After | Saved | Weighted | Fit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `app-webauthn-counter-wallet` | p256_fe_multiply | native_full_spend | 1 | 8711 | 10,063,358.661 | 829,907.725 | 9,233,450.936 | 9,233,450.936 | no → no |
| `xchain-p256-ecdsa` | p256_fe_multiply | native_full_verifier | 1 | 8711 | 10,060,198.439 | 826,747.503 | 9,233,450.936 | 4,616,725.468 | no → no |

## 4. `multiply_256`

15 of 20 matches save WU. 0 programs newly fit their budget. [Score](../METHOD.md#impact-score) = 3 × 5,301,318.9546 = 15,903,956.8638.

| Reference → implementation when different | Frontend | Scope | Sites | Calls | Before | After | Saved | Weighted | Fit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `bn254-pairing-1` | multiply_256 | native_full_verifier | 1 | 83952 | 17,915,640.822 | 11,384,511.030 | 6,531,129.792 | 3,265,564.896 | — → — |
| `xchain-ed25519` | multiply_256 | native_full_verifier | 1 | 17507 | 2,925,636.828 | 1,563,662.256 | 1,361,974.572 | 680,987.286 | no → no |
| `app-webauthn-counter-wallet` | multiply_256 | native_full_spend | 1 | 8720 | 10,063,358.661 | 9,384,977.541 | 678,381.120 | 678,381.120 | no → no |
| `xchain-p256-ecdsa` | multiply_256 | native_full_verifier | 1 | 8720 | 10,060,198.439 | 9,381,817.319 | 678,381.120 | 339,190.560 | no → no |
| `followup-eip196-bn254-ecmul` | multiply_256 | protocol_component | 1 | 16953 | 2,590,845.587 | 1,271,969.999 | 1,318,875.588 | 329,718.897 | no → no |
| `xchain-curve-stableswap-invariant` | multiply_256 | kernel | 1 | 608 | 514,052.014 | 466,752.046 | 47,299.968 | 4,729.997 | no → no |
| `followup-eip196-bn254-ecadd` | multiply_256 | protocol_component | 1 | 78 | 9,330.693 | 3,262.605 | 6,068.088 | 1,517.022 | no → no |
| `crypto-poly1305` | multiply_256 | kernel | 1 | 96 | 22,775.359 | 15,306.943 | 7,468.416 | 746.842 | no → no |
| `xchain-uniswap-v3-tick-math` | multiply_256 | kernel | 1 | 20 | 3,060.650 | 1,504.730 | 1,555.920 | 155.592 | yes → yes |
| `vts-modmul-2048` | multiply_256 | kernel | 1 | 16 | 77,698.390 | 76,453.654 | 1,244.736 | 124.474 | — → — |
| `eprint-bn254-fp2-multiply` | multiply_256 | kernel | 1 | 9 | 11,821.680 | 11,121.516 | 700.164 | 70.016 | no → no |
| `vts-modmul-1024` | multiply_256 | kernel | 1 | 8 | 27,921.468 | 27,299.100 | 622.368 | 62.237 | — → — |
| `bip441-bignum-modmul` | multiply_256 | kernel | 1 | 3 | 3,838.308 | 3,604.920 | 233.388 | 23.339 | yes → yes |
| `xchain-fullmath-muldiv` | multiply_256 | kernel | 1 | 3 | 3,813.287 | 3,579.899 | 233.388 | 23.339 | yes → yes |
| `bare/bls-fr-mul/montgomery` | multiply_256 | kernel | 1 | 3 | 318.477 | 85.089 | 233.388 | 23.339 | — → — |

## 5. `full_multiply_256`

21 of 22 matches save WU. 0 programs newly fit their budget. [Score](../METHOD.md#impact-score) = 3 × 5,233,430.7142 = 15,700,292.1426.

| Reference → implementation when different | Frontend | Scope | Sites | Calls | Before | After | Saved | Weighted | Fit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `bn254-pairing-1` | full_multiply_256 | native_full_verifier | 1 | 83952 | 17,915,640.822 | 11,606,815.926 | 6,308,824.896 | 3,154,412.448 | — → — |
| `xchain-ed25519` | full_multiply_256 | native_full_verifier | 1 | 17507 | 2,925,636.828 | 1,610,020.792 | 1,315,616.036 | 657,808.018 | no → no |
| `app-webauthn-counter-wallet` | full_multiply_256 | native_full_spend | 1 | 8720 | 10,063,358.661 | 9,408,068.101 | 655,290.560 | 655,290.560 | no → no |
| `xchain-p256-ecdsa` | full_multiply_256 | native_full_verifier | 1 | 8720 | 10,060,198.439 | 9,404,907.879 | 655,290.560 | 327,645.280 | no → no |
| `followup-eip196-bn254-ecmul` | full_multiply_256 | protocol_component | 1 | 16953 | 2,590,845.587 | 1,316,861.543 | 1,273,984.044 | 318,496.011 | no → no |
| `rsa-pss-2048-full` | full_multiply_256 | native_full_verifier | 1 | 2176 | 204,091.755 | 40,569.707 | 163,522.048 | 81,761.024 | no → no |
| `followup-bls12381-miller-double-step` | full_multiply_256 | protocol_component | 1 | 1212 | 160,986.668 | 69,907.292 | 91,079.376 | 22,769.844 | no → no |
| `xchain-curve-stableswap-invariant` | full_multiply_256 | kernel | 1 | 608 | 514,052.014 | 468,362.030 | 45,689.984 | 4,568.998 | no → no |
| `followup-eip2537-bls12381-g1add` | full_multiply_256 | protocol_component | 1 | 216 | 23,661.726 | 7,429.758 | 16,231.968 | 4,057.992 | no → no |
| `vts-modmul-2048` | full_multiply_256 | kernel | 1 | 304 | 77,698.390 | 54,853.398 | 22,844.992 | 2,284.499 | — → — |
| `followup-eip196-bn254-ecadd` | full_multiply_256 | protocol_component | 1 | 78 | 9,330.693 | 3,469.149 | 5,861.544 | 1,465.386 | no → no |
| `rsa-hinted-modmul` | full_multiply_256 | kernel | 1 | 128 | 11,928.147 | 2,309.203 | 9,618.944 | 961.894 | — → — |
| `crypto-poly1305` | full_multiply_256 | kernel | 1 | 96 | 22,775.359 | 15,561.151 | 7,214.208 | 721.421 | no → no |
| `vts-modmul-1024` | full_multiply_256 | kernel | 1 | 72 | 27,921.468 | 22,510.812 | 5,410.656 | 541.066 | — → — |
| `followup-bls12381-fp2-multiply` | full_multiply_256 | kernel | 1 | 36 | 4,487.592 | 1,782.264 | 2,705.328 | 270.533 | no → no |
| `xchain-uniswap-v3-tick-math` | full_multiply_256 | kernel | 1 | 20 | 3,060.650 | 1,557.690 | 1,502.960 | 150.296 | yes → yes |
| `bare/bls-fp-mul/montgomery` | full_multiply_256 | kernel | 1 | 12 | 1,177.769 | 275.993 | 901.776 | 90.178 | — → — |
| `eprint-bn254-fp2-multiply` | full_multiply_256 | kernel | 1 | 9 | 11,821.680 | 11,145.348 | 676.332 | 67.633 | no → no |
| `bip441-bignum-modmul` | full_multiply_256 | kernel | 1 | 3 | 3,838.308 | 3,612.864 | 225.444 | 22.544 | yes → yes |
| `xchain-fullmath-muldiv` | full_multiply_256 | kernel | 1 | 3 | 3,813.287 | 3,587.843 | 225.444 | 22.544 | yes → yes |
| `bare/bls-fr-mul/montgomery` | full_multiply_256 | kernel | 1 | 3 | 318.477 | 93.033 | 225.444 | 22.544 | — → — |

## 6. `ed25519_fe_multiply`

1 of 1 matches save WU. 0 programs newly fit their budget. [Score](../METHOD.md#impact-score) = 2 × 1,179,405.21 = 2,358,810.42.

| Reference → implementation when different | Frontend | Scope | Sites | Calls | Before | After | Saved | Weighted | Fit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `xchain-ed25519` | ed25519_fe_multiply | native_full_verifier | 1 | 5835 | 2,925,636.828 | 566,826.408 | 2,358,810.420 | 1,179,405.210 | no → no |

## 7. `full_add_512`

20 of 22 matches save WU. 0 programs newly fit their budget. [Score](../METHOD.md#impact-score) = 3 × 742,934.6844 = 2,228,804.0532.

| Reference → implementation when different | Frontend | Scope | Sites | Calls | Before | After | Saved | Weighted | Fit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `bn254-pairing-1` | full_add_512 | native_full_verifier | 1 | 27984 | 17,915,640.822 | 16,611,250.614 | 1,304,390.208 | 652,195.104 | — → — |
| `followup-eip196-bn254-ecmul` | full_add_512 | protocol_component | 1 | 5651 | 2,590,845.587 | 2,327,441.175 | 263,404.412 | 65,851.103 | no → no |
| `followup-bls12381-miller-double-step` | full_add_512 | protocol_component | 1 | 919 | 160,986.668 | 118,150.240 | 42,836.428 | 10,709.107 | no → no |
| `rsa-pss-2048-full` | full_add_512 | native_full_verifier | 1 | 208 | 204,091.755 | 194,396.459 | 9,695.296 | 4,847.648 | no → no |
| `xchain-curve-stableswap-invariant` | full_add_512 | kernel | 1 | 896 | 514,052.014 | 472,287.662 | 41,764.352 | 4,176.435 | no → no |
| `vts-modmul-2048` | full_add_512 | kernel | 1 | 296 | 77,698.390 | 63,901.238 | 13,797.152 | 1,379.715 | — → — |
| `app-webauthn-counter-wallet` | full_add_512 | native_full_spend | 1 | 21 | 10,063,358.661 | 10,062,379.809 | 978.852 | 978.852 | no → no |
| `followup-eip2537-bls12381-g1add` | full_add_512 | protocol_component | 1 | 84 | 23,661.726 | 19,746.318 | 3,915.408 | 978.852 | no → no |
| `vts-modmul-1024` | full_add_512 | kernel | 1 | 108 | 27,921.468 | 22,887.372 | 5,034.096 | 503.410 | — → — |
| `xchain-p256-ecdsa` | full_add_512 | native_full_verifier | 1 | 21 | 10,060,198.439 | 10,059,219.587 | 978.852 | 489.426 | no → no |
| `followup-eip196-bn254-ecadd` | full_add_512 | protocol_component | 1 | 26 | 9,330.693 | 8,118.781 | 1,211.912 | 302.978 | no → no |
| `xchain-ed25519` | full_add_512 | native_full_verifier | 1 | 7 | 2,925,636.828 | 2,925,310.544 | 326.284 | 163.142 | no → no |
| `followup-bls12381-fp2-multiply` | full_add_512 | kernel | 1 | 23 | 4,487.592 | 3,415.516 | 1,072.076 | 107.208 | no → no |
| `eprint-bn254-fp2-multiply` | full_add_512 | kernel | 1 | 21 | 11,821.680 | 10,842.828 | 978.852 | 97.885 | no → no |
| `rsa-hinted-modmul` | full_add_512 | kernel | 1 | 12 | 11,928.147 | 11,368.803 | 559.344 | 55.934 | — → — |
| `bip441-bignum-modmul` | full_add_512 | kernel | 1 | 7 | 3,838.308 | 3,512.024 | 326.284 | 32.628 | yes → yes |
| `xchain-fullmath-muldiv` | full_add_512 | kernel | 1 | 7 | 3,813.287 | 3,487.003 | 326.284 | 32.628 | yes → yes |
| `bare/bls-fp-mul/montgomery` | full_add_512 | kernel | 1 | 3 | 1,177.769 | 1,037.933 | 139.836 | 13.984 | — → — |
| `bare/bls-fp-add/canonical` | full_add_512 | kernel | 1 | 2 | 132.568 | 39.344 | 93.224 | 9.322 | — → — |
| `bare/bls-fp-sub/canonical` | full_add_512 | kernel | 1 | 2 | 125.055 | 31.831 | 93.224 | 9.322 | — → — |

## 8. `div_mod_512`

10 of 11 matches save WU. 1 programs newly fit their budget. [Score](../METHOD.md#impact-score) = 3 × 412,398.77435 = 1,237,196.32305.

| Reference → implementation when different | Frontend | Scope | Sites | Calls | Before | After | Saved | Weighted | Fit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `followup-eip196-bn254-ecmul` → `plain-ecmul` | div_mod_512 | protocol_component | 1 | 5642 | 2,590,845.587 | 1,221,015.732 | 1,369,829.855 | 342,457.464 | no → no |
| `xchain-curve-stableswap-invariant` | div_mod_512 | kernel | 1 | 128 | 514,052.014 | 38,109.614 | 475,942.400 | 47,594.240 | no → no |
| `app-webauthn-counter-wallet` | div_mod_512 | native_full_spend | 1 | 3 | 10,063,358.661 | 10,052,203.761 | 11,154.900 | 11,154.900 | no → no |
| `xchain-p256-ecdsa` | div_mod_512 | native_full_verifier | 1 | 3 | 10,060,198.439 | 10,049,043.539 | 11,154.900 | 5,577.450 | no → no |
| `followup-eip196-bn254-ecadd` → `plain-ecadd` | div_mod_512 | protocol_component | 1 | 12 | 9,330.693 | 1,837.443 | 7,493.250 | 1,873.312 | no → no |
| `xchain-ed25519` | div_mod_512 | native_full_verifier | 1 | 1 | 2,925,636.828 | 2,921,918.528 | 3,718.300 | 1,859.150 | no → no |
| `eprint-bn254-fp2-multiply` | div_mod_512 | kernel | 1 | 3 | 11,821.680 | 666.780 | 11,154.900 | 1,115.490 | no → yes |
| `bip441-bignum-modmul` | div_mod_512 | kernel | 1 | 1 | 3,838.308 | 120.008 | 3,718.300 | 371.830 | yes → yes |
| `xchain-fullmath-muldiv` | div_mod_512 | kernel | 1 | 1 | 3,813.287 | 94.987 | 3,718.300 | 371.830 | yes → yes |
| `bare/bls-fr-mul/montgomery` → `bare/bls-fr-mul/param` | div_mod_512 | kernel | 1 | 1 | 318.477 | 87.396 | 231.081 | 23.108 | — → — |

## 9. `keccak_f1600`

12 of 12 matches save WU. 11 programs newly fit their budget. [Score](../METHOD.md#impact-score) = 3 × 411,786.3496 = 1,235,359.0488.

| Reference → implementation when different | Frontend | Scope | Sites | Calls | Before | After | Saved | Weighted | Fit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `app-vaa-bridge-replay-payout` | keccak_f1600 | native_full_spend | 1 | 22 | 136,523.527 | 9,996.995 | 126,526.532 | 126,526.532 | no → yes |
| `app-fairswap-file-sale` | keccak_f1600 | native_full_spend | 1 | 16 | 93,362.551 | 1,343.255 | 92,019.296 | 92,019.296 | no → yes |
| `xchain-wormhole-13-of-19` | keccak_f1600 | native_full_verifier | 1 | 21 | 128,724.783 | 7,949.457 | 120,775.326 | 60,387.663 | no → no |
| `app-compressed-asset-transfer` | keccak_f1600 | native_full_spend | 1 | 8 | 48,300.329 | 2,290.681 | 46,009.648 | 46,009.648 | no → yes |
| `app-permit2-bitmap-transfer` | keccak_f1600 | native_full_spend | 1 | 6 | 37,217.352 | 2,710.116 | 34,507.236 | 34,507.236 | no → yes |
| `app-ocr-report-state-machine` | keccak_f1600 | native_full_spend | 1 | 5 | 31,208.149 | 2,452.119 | 28,756.030 | 28,756.030 | no → yes |
| `xchain-eip712-permit` | keccak_f1600 | protocol_component | 1 | 4 | 24,042.559 | 1,037.735 | 23,004.824 | 5,751.206 | no → yes |
| `xchain-keccak-merkle-membership` | keccak_f1600 | protocol_component | 1 | 4 | 23,783.769 | 778.945 | 23,004.824 | 5,751.206 | no → yes |
| `app-sealed-bid-auction-escrow` | keccak_f1600 | native_full_spend | 1 | 1 | 6,910.538 | 1,159.332 | 5,751.206 | 5,751.206 | no → yes |
| `crypto-shake256-xof` | keccak_f1600 | kernel | 1 | 5 | 48,583.398 | 19,827.368 | 28,756.030 | 2,875.603 | no → yes |
| `xchain-ecrecover` | keccak_f1600 | native_full_verifier | 1 | 1 | 6,147.718 | 396.512 | 5,751.206 | 2,875.603 | no → yes |
| `xchain-keccak256` | keccak_f1600 | kernel | 1 | 1 | 5,775.502 | 24.296 | 5,751.206 | 575.121 | no → yes |

## 10. `qm31_mul`

3 of 3 matches save WU. 1 programs newly fit their budget. [Score](../METHOD.md#impact-score) = 2 × 607,907.2032 = 1,215,814.4064.

| Reference → implementation when different | Frontend | Scope | Sites | Calls | Before | After | Saved | Weighted | Fit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `stark-fibonacci-full` | qm31_mul | native_full_verifier | 1 | 5066 | 1,497,462.342 | 281,743.926 | 1,215,718.416 | 607,859.208 | no → yes |
| `stark-qm31-mul` | qm31_mul | kernel | 1 | 1 | 245.781 | 5.805 | 239.976 | 23.998 | yes → yes |
| `stark-fri-fold` | qm31_mul | kernel | 1 | 1 | 346.899 | 106.923 | 239.976 | 23.998 | yes → yes |

## 11. `bn254_fp_multiply`

4 of 4 matches save WU. 2 programs newly fit their budget. [Score](../METHOD.md#impact-score) = 2 × 463,665.23365 = 927,330.46730.

| Reference → implementation when different | Frontend | Scope | Sites | Calls | Before | After | Saved | Weighted | Fit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `followup-eip196-bn254-ecmul` → `plain-ecmul` | bn254_fp_multiply | protocol_component | 1 | 5642 | 2,590,845.587 | 749,248.618 | 1,841,596.969 | 460,399.242 | no → no |
| `followup-eip196-bn254-ecadd` → `plain-ecadd` | bn254_fp_multiply | protocol_component | 1 | 12 | 9,330.693 | 834.039 | 8,496.654 | 2,124.164 | no → yes |
| `eprint-bn254-fp2-multiply` | bn254_fp_multiply | kernel | 1 | 3 | 11,821.680 | 415.929 | 11,405.751 | 1,140.575 | no → yes |
| `bare/bn254-fp-mul/crt` → `bare/bn254-fp-mul/frozen-plain` | bn254_fp_multiply | kernel | 1 | 1 | 12.947 | 0.419 | 12.528 | 1.253 | — → — |

## 12. `m31_mul`

5 of 5 matches save WU. 1 programs newly fit their budget. [Score](../METHOD.md#impact-score) = 2 × 407,931.8814 = 815,863.7628.

| Reference → implementation when different | Frontend | Scope | Sites | Calls | Before | After | Saved | Weighted | Fit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `stark-fibonacci-full` | m31_mul | native_full_verifier | 1 | 81056 | 1,497,462.342 | 681,795.814 | 815,666.528 | 407,833.264 | no → no |
| `stark-m31-inv` | m31_mul | kernel | 1 | 61 | 697.571 | 83.728 | 613.843 | 61.384 | no → yes |
| `stark-fri-fold` | m31_mul | kernel | 1 | 20 | 346.899 | 145.639 | 201.260 | 20.126 | yes → yes |
| `stark-qm31-mul` | m31_mul | kernel | 1 | 16 | 245.781 | 84.773 | 161.008 | 16.101 | yes → yes |
| `stark-m31-mul` | m31_mul | kernel | 1 | 1 | 11.744 | 1.681 | 10.063 | 1.006 | yes → yes |

## 13. `div_mod_256`

7 of 7 matches save WU. 2 programs newly fit their budget. [Score](../METHOD.md#impact-score) = 3 × 225,035.7286 = 675,107.1858.

| Reference → implementation when different | Frontend | Scope | Sites | Calls | Before | After | Saved | Weighted | Fit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `app-weighted-pool-transition` | div_mod_256 | native_full_spend | 1 | 82 | 152,067.689 | 25,849.979 | 126,217.710 | 126,217.710 | no → no |
| `app-pendle-term-market-transition` | div_mod_256 | native_full_spend | 1 | 46 | 150,583.704 | 77,783.351 | 72,800.353 | 72,800.353 | no → no |
| `app-concentrated-pool-swap` | div_mod_256 | native_full_spend | 1 | 8 | 22,235.642 | 9,705.212 | 12,530.430 | 12,530.430 | no → yes |
| `app-proactive-market-maker-private-pool` | div_mod_256 | native_full_spend | 1 | 9 | 114,255.531 | 102,355.029 | 11,900.502 | 11,900.502 | no → no |
| `app-lmsr-prediction-market` | div_mod_256 | native_full_spend | 1 | 1 | 17,404.636 | 16,082.358 | 1,322.278 | 1,322.278 | no → yes |
| `xchain-uniswap-v3-tick-math` | div_mod_256 | kernel | 1 | 1 | 3,060.650 | 1,738.372 | 1,322.278 | 132.228 | yes → yes |
| `xchain-uniswap-v2-amount-out` | div_mod_256 | kernel | 1 | 1 | 1,494.744 | 172.466 | 1,322.278 | 132.228 | yes → yes |

## 14. `ecrecover`

6 of 6 matches save WU. 1 programs newly fit their budget. [Score](../METHOD.md#impact-score) = 2 × 194,688.31575 = 389,376.63150.

| Reference → implementation when different | Frontend | Scope | Sites | Calls | Before | After | Saved | Weighted | Fit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `app-vaa-bridge-replay-payout` | ecrecover | native_full_spend | 1 | 19 | 136,523.527 | 21,823.434 | 114,700.093 | 114,700.093 | no → no |
| `xchain-wormhole-13-of-19` | ecrecover | native_full_verifier | 1 | 19 | 128,724.783 | 14,024.690 | 114,700.093 | 57,350.046 | no → no |
| `app-ocr-report-state-machine` | ecrecover | native_full_spend | 1 | 2 | 31,208.149 | 19,134.455 | 12,073.694 | 12,073.694 | no → no |
| `app-permit2-bitmap-transfer` | ecrecover | native_full_spend | 1 | 1 | 37,217.352 | 31,180.505 | 6,036.847 | 6,036.847 | no → no |
| `xchain-ecrecover` | ecrecover | native_full_verifier | 1 | 1 | 6,147.718 | 110.871 | 6,036.847 | 3,018.424 | no → yes |
| `xchain-eip712-permit` | ecrecover | protocol_component | 1 | 1 | 24,042.559 | 18,005.712 | 6,036.847 | 1,509.212 | no → no |

## 15. `sha256_wots_chain_16`

2 of 2 matches save WU. 1 programs newly fit their budget. [Score](../METHOD.md#impact-score) = 3 × 128,064.549 = 384,193.647.

| Reference → implementation when different | Frontend | Scope | Sites | Calls | Before | After | Saved | Weighted | Fit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `pq-slh-dsa-sha2-128s` | sha256_wots_chain_16_fixed | native_full_verifier | 1 | 245 | 275,877.127 | 26,588.157 | 249,288.970 | 124,644.485 | no → yes |
| `pq-shrincs-stateful` | sha256_wots_chain_16 | native_full_verifier | 1 | 32 | 15,175.556 | 8,335.428 | 6,840.128 | 3,420.064 | no → no |

## 16. `full_multiply_512`

8 of 8 matches save WU. 0 programs newly fit their budget. [Score](../METHOD.md#impact-score) = 3 × 121,702.2412 = 365,106.7236.

| Reference → implementation when different | Frontend | Scope | Sites | Calls | Before | After | Saved | Weighted | Fit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `rsa-pss-2048-full` | full_multiply_512 | native_full_verifier | 1 | 544 | 204,091.755 | 27,283.051 | 176,808.704 | 88,404.352 | no → no |
| `followup-bls12381-miller-double-step` | full_multiply_512 | protocol_component | 1 | 303 | 160,986.668 | 62,506.820 | 98,479.848 | 24,619.962 | no → no |
| `followup-eip2537-bls12381-g1add` | full_multiply_512 | protocol_component | 1 | 54 | 23,661.726 | 6,110.862 | 17,550.864 | 4,387.716 | no → no |
| `vts-modmul-2048` | full_multiply_512 | kernel | 1 | 72 | 77,698.390 | 54,297.238 | 23,401.152 | 2,340.115 | — → — |
| `rsa-hinted-modmul` | full_multiply_512 | kernel | 1 | 32 | 11,928.147 | 1,527.635 | 10,400.512 | 1,040.051 | — → — |
| `vts-modmul-1024` | full_multiply_512 | kernel | 1 | 16 | 27,921.468 | 22,721.212 | 5,200.256 | 520.026 | — → — |
| `followup-bls12381-fp2-multiply` | full_multiply_512 | kernel | 1 | 9 | 4,487.592 | 1,562.448 | 2,925.144 | 292.514 | no → no |
| `bare/bls-fp-mul/montgomery` | full_multiply_512 | kernel | 1 | 3 | 1,177.769 | 202.721 | 975.048 | 97.505 | — → — |

## 17. `multiply_128`

19 of 27 matches save WU. 1 programs newly fit their budget. [Score](../METHOD.md#impact-score) = 3 × 37,263.408 = 111,790.224.

| Reference → implementation when different | Frontend | Scope | Sites | Calls | Before | After | Saved | Weighted | Fit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `app-stableswap-pool-transition` | multiply_128 | native_full_spend | 1 | 1536 | 218,376.473 | 193,861.913 | 24,514.560 | 24,514.560 | no → no |
| `app-weighted-pool-transition` | multiply_128 | native_full_spend | 1 | 288 | 152,067.689 | 147,471.209 | 4,596.480 | 4,596.480 | no → no |
| `app-pendle-term-market-transition` | multiply_128 | native_full_spend | 1 | 265 | 150,583.704 | 146,354.304 | 4,229.400 | 4,229.400 | no → no |
| `app-lmsr-prediction-market` | multiply_128 | native_full_spend | 1 | 77 | 17,404.636 | 16,175.716 | 1,228.920 | 1,228.920 | no → yes |
| `xchain-curve-stableswap-invariant` | multiply_128 | kernel | 1 | 512 | 514,052.014 | 505,880.494 | 8,171.520 | 817.152 | no → no |
| `app-concentrated-pool-swap` | multiply_128 | native_full_spend | 1 | 48 | 22,235.642 | 21,469.562 | 766.080 | 766.080 | no → no |
| `app-proactive-market-maker-private-pool` | multiply_128 | native_full_spend | 1 | 35 | 114,255.531 | 113,696.931 | 558.600 | 558.600 | no → no |
| `app-webauthn-counter-wallet` | multiply_128 | native_full_spend | 1 | 12 | 10,063,358.661 | 10,063,167.141 | 191.520 | 191.520 | no → no |
| `xchain-p256-ecdsa` | multiply_128 | native_full_verifier | 1 | 12 | 10,060,198.439 | 10,060,006.919 | 191.520 | 95.760 | no → no |
| `app-lido-fifo-withdrawal-queue` | multiply_128 | native_full_spend | 1 | 6 | 2,288.682 | 2,192.922 | 95.760 | 95.760 | yes → yes |
| `vts-modmul-2048` | multiply_128 | kernel | 1 | 32 | 77,698.390 | 77,187.670 | 510.720 | 51.072 | — → — |
| `xchain-ed25519` | multiply_128 | native_full_verifier | 1 | 4 | 2,925,636.828 | 2,925,572.988 | 63.840 | 31.920 | no → no |
| `vts-modmul-1024` | multiply_128 | kernel | 1 | 16 | 27,921.468 | 27,666.108 | 255.360 | 25.536 | — → — |
| `eprint-bn254-fp2-multiply` | multiply_128 | kernel | 1 | 12 | 11,821.680 | 11,630.160 | 191.520 | 19.152 | no → no |
| `ethsol-lending-liquidation` | multiply_128 | native_full_spend | 1 | 1 | 138.722 | 122.762 | 15.960 | 15.960 | yes → yes |
| `xchain-uniswap-v2-amount-out` | multiply_128 | kernel | 1 | 6 | 1,494.744 | 1,398.984 | 95.760 | 9.576 | yes → yes |
| `bip441-bignum-modmul` | multiply_128 | kernel | 1 | 4 | 3,838.308 | 3,774.468 | 63.840 | 6.384 | yes → yes |
| `xchain-fullmath-muldiv` | multiply_128 | kernel | 1 | 4 | 3,813.287 | 3,749.447 | 63.840 | 6.384 | yes → yes |
| `xchain-uniswap-v3-tick-math` | multiply_128 | kernel | 1 | 2 | 3,060.650 | 3,028.730 | 31.920 | 3.192 | yes → yes |

## 18. `mod_multiply_512`

4 of 4 matches save WU. 1 programs newly fit their budget. [Score](../METHOD.md#impact-score) = 3 × 35,324.50155 = 105,973.50465.

| Reference → implementation when different | Frontend | Scope | Sites | Calls | Before | After | Saved | Weighted | Fit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `followup-bls12381-miller-double-step` → `followup-bls12381-miller-double-step-Param` | mod_multiply_512 | protocol_component | 1 | 101 | 160,986.668 | 42,695.771 | 118,290.897 | 29,572.724 | no → no |
| `followup-eip2537-bls12381-g1add` → `followup-eip2537-bls12381-g1add-Param` | mod_multiply_512 | protocol_component | 1 | 12 | 23,661.726 | 2,528.532 | 21,133.194 | 5,283.298 | no → no |
| `followup-bls12381-fp2-multiply` → `followup-bls12381-fp2-multiply-Param` | mod_multiply_512 | kernel | 1 | 3 | 4,487.592 | 974.001 | 3,513.591 | 351.359 | no → yes |
| `bare/bls-fp-mul/montgomery` → `bare/bls-fp-mul/param` | mod_multiply_512 | kernel | 1 | 1 | 1,177.769 | 6.572 | 1,171.197 | 117.120 | — → — |

## 19. `sha512_compress`

4 of 4 matches save WU. 2 programs newly fit their budget. [Score](../METHOD.md#impact-score) = 3 × 31,530.9402 = 94,592.8206.

| Reference → implementation when different | Frontend | Scope | Sites | Calls | Before | After | Saved | Weighted | Fit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `app-bip32-public-hd-withdrawal` | sha512_compress | native_full_spend | 1 | 4 | 22,481.299 | 735.823 | 21,745.476 | 21,745.476 | no → yes |
| `app-bip47-notification-payment-client` | sha512_compress | client | 1 | 12 | 69,731.129 | 4,494.701 | 65,236.428 | 6,523.643 | — → — |
| `xchain-ed25519` | sha512_compress | native_full_verifier | 1 | 1 | 2,925,636.828 | 2,920,200.459 | 5,436.369 | 2,718.184 | no → no |
| `xchain-sha512` | sha512_compress | kernel | 1 | 1 | 5,454.166 | 17.797 | 5,436.369 | 543.637 | no → yes |

## 20. `lt_256`

47 of 53 matches save WU. 2 programs newly fit their budget. [Score](../METHOD.md#impact-score) = 3 × 26,258.9965 = 78,776.9895.

| Reference → implementation when different | Frontend | Scope | Sites | Calls | Before | After | Saved | Weighted | Fit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `app-proactive-market-maker-private-pool` | lt_256 | native_full_spend | 1 | 521 | 114,255.531 | 100,008.265 | 14,247.266 | 14,247.266 | no → no |
| `app-weighted-pool-transition` | lt_256 | native_full_spend | 1 | 96 | 152,067.689 | 149,442.473 | 2,625.216 | 2,625.216 | no → no |
| `app-pendle-term-market-transition` | lt_256 | native_full_spend | 1 | 67 | 150,583.704 | 148,751.522 | 1,832.182 | 1,832.182 | no → no |
| `xchain-curve-stableswap-invariant` | lt_256 | kernel | 1 | 611 | 514,052.014 | 497,343.608 | 16,708.406 | 1,670.841 | no → no |
| `app-vaa-bridge-replay-payout` | lt_256 | native_full_spend | 1 | 40 | 136,523.527 | 135,429.687 | 1,093.840 | 1,093.840 | no → no |
| `xchain-wormhole-13-of-19` | lt_256 | native_full_verifier | 1 | 38 | 128,724.783 | 127,685.635 | 1,039.148 | 519.574 | no → no |
| `app-silent-payment-output-covenant` | lt_256 | native_full_spend | 1 | 17 | 4,296.691 | 3,831.809 | 464.882 | 464.882 | yes → yes |
| `app-webauthn-counter-wallet` | lt_256 | native_full_spend | 1 | 15 | 10,063,358.661 | 10,062,948.471 | 410.190 | 410.190 | no → no |
| `followup-frost-secp256k1-transcript` | lt_256 | native_full_verifier | 1 | 27 | 3,830.371 | 3,092.029 | 738.342 | 369.171 | no → no |
| `bip340-batch-verification-4` | lt_256 | native_full_verifier | 1 | 24 | 3,783.409 | 3,127.105 | 656.304 | 328.152 | no → no |
| `app-concentrated-pool-swap` | lt_256 | native_full_spend | 1 | 10 | 22,235.642 | 21,962.182 | 273.460 | 273.460 | no → no |
| `app-bitcoin-spv-payment-receipt` | lt_256 | native_full_spend | 1 | 8 | 1,294.901 | 1,076.133 | 218.768 | 218.768 | yes → yes |
| `xchain-p256-ecdsa` | lt_256 | native_full_verifier | 1 | 15 | 10,060,198.439 | 10,059,788.249 | 410.190 | 205.095 | no → no |
| `app-bip174-mixed-psbt-finalizer-extractor` | lt_256 | client | 1 | 68 | 5,679.600 | 3,820.072 | 1,859.528 | 185.953 | — → — |
| `eprint-ring-sig` | lt_256 | native_full_verifier | 1 | 13 | 1,246.504 | 891.006 | 355.498 | 177.749 | no → yes |
| `app-numeric-dlc-adaptor-cet` | lt_256 | client | 1 | 49 | 4,083.550 | 2,743.596 | 1,339.954 | 133.995 | — → — |
| `app-permit2-bitmap-transfer` | lt_256 | native_full_spend | 1 | 4 | 37,217.352 | 37,107.968 | 109.384 | 109.384 | no → no |
| `app-ocr-report-state-machine` | lt_256 | native_full_spend | 1 | 4 | 31,208.149 | 31,098.765 | 109.384 | 109.384 | no → no |
| `eprint-dleq-cashu` | lt_256 | native_full_verifier | 1 | 8 | 635.639 | 416.871 | 218.768 | 109.384 | yes → yes |
| `eprint-adaptor-sig` | lt_256 | native_full_verifier | 1 | 7 | 407.577 | 216.155 | 191.422 | 95.711 | yes → yes |
| `vts-modmul-2048` | lt_256 | kernel | 1 | 32 | 77,698.390 | 76,823.318 | 875.072 | 87.507 | — → — |
| `app-op-evict-complete` | lt_256 | native_full_spend | 1 | 3 | 495.451 | 413.413 | 82.038 | 82.038 | yes → yes |
| `app-bip32-public-hd-withdrawal` | lt_256 | native_full_spend | 1 | 3 | 22,481.299 | 22,399.261 | 82.038 | 82.038 | no → no |
| `bn254-pairing-1` | lt_256 | native_full_verifier | 1 | 6 | 17,915,640.822 | 17,915,476.746 | 164.076 | 82.038 | — → — |
| `app-bolt12-invoice-authorization` | lt_256 | client | 1 | 29 | 2,668.522 | 1,875.488 | 793.034 | 79.303 | — → — |
| `eprint-frost-signature-share` | lt_256 | protocol_component | 1 | 10 | 587.039 | 313.579 | 273.460 | 68.365 | yes → yes |
| `eprint-blind-schnorr-response` | lt_256 | protocol_component | 1 | 9 | 1,189.997 | 943.883 | 246.114 | 61.528 | no → yes |
| `xchain-ed25519` | lt_256 | native_full_verifier | 1 | 4 | 2,925,636.828 | 2,925,527.444 | 109.384 | 54.692 | no → no |
| `xchain-secp256k1-ecdsa` | lt_256 | native_full_verifier | 1 | 4 | 245.314 | 135.930 | 109.384 | 54.692 | yes → yes |
| `app-lmsr-prediction-market` | lt_256 | native_full_spend | 1 | 2 | 17,404.636 | 17,349.944 | 54.692 | 54.692 | no → no |
| `eprint-bn254-fp2-multiply` | lt_256 | kernel | 1 | 16 | 11,821.680 | 11,384.144 | 437.536 | 43.754 | no → no |
| `vts-modmul-1024` | lt_256 | kernel | 1 | 16 | 27,921.468 | 27,483.932 | 437.536 | 43.754 | — → — |
| `bip348-csfs` | lt_256 | native_full_verifier | 1 | 3 | 408.282 | 326.244 | 82.038 | 41.019 | yes → yes |
| `app-point-time-locked-payment` | lt_256 | native_full_spend | 1 | 1 | 153.863 | 126.517 | 27.346 | 27.346 | yes → yes |
| `app-bip47-notification-payment-client` | lt_256 | client | 1 | 10 | 69,731.129 | 69,457.669 | 273.460 | 27.346 | — → — |
| `xchain-ecrecover` | lt_256 | native_full_verifier | 1 | 2 | 6,147.718 | 6,093.026 | 54.692 | 27.346 | no → no |
| `app-sealed-bid-auction-escrow` | lt_256 | native_full_spend | 1 | 1 | 6,910.538 | 6,883.192 | 27.346 | 27.346 | no → no |
| `ethsol-lending-liquidation` | lt_256 | native_full_spend | 1 | 1 | 138.722 | 111.376 | 27.346 | 27.346 | yes → yes |
| `followup-eip196-bn254-ecadd` | lt_256 | protocol_component | 1 | 4 | 9,330.693 | 9,221.309 | 109.384 | 27.346 | no → no |
| `app-ark-round-refresh` | lt_256 | client | 1 | 7 | 5,897.705 | 5,706.283 | 191.422 | 19.142 | — → — |
| `bip441-bignum-modmul` | lt_256 | kernel | 1 | 5 | 3,838.308 | 3,701.578 | 136.730 | 13.673 | yes → yes |
| `xchain-eip712-permit` | lt_256 | protocol_component | 1 | 2 | 24,042.559 | 23,987.867 | 54.692 | 13.673 | no → no |
| `followup-eip196-bn254-ecmul` | lt_256 | protocol_component | 1 | 2 | 2,590,845.587 | 2,590,790.895 | 54.692 | 13.673 | no → no |
| `xchain-fullmath-muldiv` | lt_256 | kernel | 1 | 4 | 3,813.287 | 3,703.903 | 109.384 | 10.938 | yes → yes |
| `bip449-tweakadd` | lt_256 | kernel | 1 | 1 | 196.394 | 169.048 | 27.346 | 2.735 | yes → yes |
| `xchain-uniswap-v3-tick-math` | lt_256 | kernel | 1 | 1 | 3,060.650 | 3,033.304 | 27.346 | 2.735 | yes → yes |
| `xchain-uniswap-v2-amount-out` | lt_256 | kernel | 1 | 1 | 1,494.744 | 1,467.398 | 27.346 | 2.735 | yes → yes |

## 21. `div_mod_1024`

4 of 4 matches save WU. 0 programs newly fit their budget. [Score](../METHOD.md#impact-score) = 3 × 25,547.97555 = 76,643.92665.

| Reference → implementation when different | Frontend | Scope | Sites | Calls | Before | After | Saved | Weighted | Fit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `followup-bls12381-miller-double-step` → `followup-bls12381-miller-double-step-Param` | div_mod_1024 | protocol_component | 1 | 101 | 160,986.668 | 77,161.011 | 83,825.657 | 20,956.414 | no → no |
| `followup-eip2537-bls12381-g1add` → `followup-eip2537-bls12381-g1add-Param` | div_mod_1024 | protocol_component | 1 | 12 | 23,661.726 | 6,623.412 | 17,038.314 | 4,259.578 | no → no |
| `followup-bls12381-fp2-multiply` → `followup-bls12381-fp2-multiply-Param` | div_mod_1024 | kernel | 1 | 3 | 4,487.592 | 1,997.721 | 2,489.871 | 248.987 | no → no |
| `bare/bls-fp-mul/montgomery` → `bare/bls-fp-mul/param` | div_mod_1024 | kernel | 1 | 1 | 1,177.769 | 347.812 | 829.957 | 82.996 | — → — |

## 22. `bls12_381_fp_multiply`

4 of 4 matches save WU. 1 programs newly fit their budget. [Score](../METHOD.md#impact-score) = 2 × 35,489.3823 = 70,978.7646.

| Reference → implementation when different | Frontend | Scope | Sites | Calls | Before | After | Saved | Weighted | Fit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `followup-bls12381-miller-double-step` → `followup-bls12381-miller-double-step-Param` | bls12_381_fp_multiply | protocol_component | 1 | 101 | 160,986.668 | 42,114.516 | 118,872.152 | 29,718.038 | no → no |
| `followup-eip2537-bls12381-g1add` → `followup-eip2537-bls12381-g1add-Param` | bls12_381_fp_multiply | protocol_component | 1 | 12 | 23,661.726 | 2,459.472 | 21,202.254 | 5,300.564 | no → no |
| `followup-bls12381-fp2-multiply` → `followup-bls12381-fp2-multiply-Param` | bls12_381_fp_multiply | kernel | 1 | 3 | 4,487.592 | 956.736 | 3,530.856 | 353.086 | no → yes |
| `bare/bls-fp-mul/montgomery` → `bare/bls-fp-mul/param` | bls12_381_fp_multiply | kernel | 1 | 1 | 1,177.769 | 0.817 | 1,176.952 | 117.695 | — → — |

## 23. `sha256_pair`

7 of 7 matches save WU. 0 programs newly fit their budget. [Score](../METHOD.md#impact-score) = 3 × 14,944.405 = 44,833.215.

| Reference → implementation when different | Frontend | Scope | Sites | Calls | Before | After | Saved | Weighted | Fit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `stark-fibonacci-full` | sha256_pair | native_full_verifier | 1 | 7167 | 1,497,462.342 | 1,467,862.632 | 29,599.710 | 14,799.855 | no → no |
| `app-merkle-key` | sha256_pair | native_full_spend | 1 | 16 | 242.966 | 176.886 | 66.080 | 66.080 | yes → yes |
| `app-payment-pool-internal-transfer` | sha256_pair | native_full_spend | 1 | 8 | 522.699 | 489.659 | 33.040 | 33.040 | yes → yes |
| `app-payment-pool-merkle-exit` | sha256_pair | native_full_spend | 1 | 4 | 442.566 | 426.046 | 16.520 | 16.520 | yes → yes |
| `app-payment-pool-funded-deposit` | sha256_pair | native_full_spend | 1 | 4 | 372.067 | 355.547 | 16.520 | 16.520 | yes → yes |
| `app-merkle-distributor-bitmap` | sha256_pair | native_full_spend | 1 | 2 | 408.583 | 400.323 | 8.260 | 8.260 | yes → yes |
| `app-bitcoin-spv-payment-receipt` | sha256_pair | native_full_spend | 1 | 1 | 1,294.901 | 1,290.771 | 4.130 | 4.130 | yes → yes |

## 24. `full_subtract_512`

15 of 19 matches save WU. 0 programs newly fit their budget. [Score](../METHOD.md#impact-score) = 3 × 10,035.8818 = 30,107.6454.

| Reference → implementation when different | Frontend | Scope | Sites | Calls | Before | After | Saved | Weighted | Fit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `followup-bls12381-miller-double-step` | full_subtract_512 | protocol_component | 1 | 419 | 160,986.668 | 137,276.296 | 23,710.372 | 5,927.593 | no → no |
| `xchain-curve-stableswap-invariant` | full_subtract_512 | kernel | 1 | 384 | 514,052.014 | 492,322.222 | 21,729.792 | 2,172.979 | no → no |
| `app-webauthn-counter-wallet` | full_subtract_512 | native_full_spend | 1 | 9 | 10,063,358.661 | 10,062,849.369 | 509.292 | 509.292 | no → no |
| `followup-eip2537-bls12381-g1add` | full_subtract_512 | protocol_component | 1 | 36 | 23,661.726 | 21,624.558 | 2,037.168 | 509.292 | no → no |
| `vts-modmul-2048` | full_subtract_512 | kernel | 1 | 48 | 77,698.390 | 74,982.166 | 2,716.224 | 271.622 | — → — |
| `xchain-p256-ecdsa` | full_subtract_512 | native_full_verifier | 1 | 9 | 10,060,198.439 | 10,059,689.147 | 509.292 | 254.646 | no → no |
| `vts-modmul-1024` | full_subtract_512 | kernel | 1 | 24 | 27,921.468 | 26,563.356 | 1,358.112 | 135.811 | — → — |
| `xchain-ed25519` | full_subtract_512 | native_full_verifier | 1 | 3 | 2,925,636.828 | 2,925,467.064 | 169.764 | 84.882 | no → no |
| `followup-bls12381-fp2-multiply` | full_subtract_512 | kernel | 1 | 12 | 4,487.592 | 3,808.536 | 679.056 | 67.906 | no → no |
| `eprint-bn254-fp2-multiply` | full_subtract_512 | kernel | 1 | 9 | 11,821.680 | 11,312.388 | 509.292 | 50.929 | no → no |
| `bip441-bignum-modmul` | full_subtract_512 | kernel | 1 | 3 | 3,838.308 | 3,668.544 | 169.764 | 16.976 | yes → yes |
| `xchain-fullmath-muldiv` | full_subtract_512 | kernel | 1 | 3 | 3,813.287 | 3,643.523 | 169.764 | 16.976 | yes → yes |
| `bare/bls-fp-add/canonical` | full_subtract_512 | kernel | 1 | 1 | 132.568 | 75.980 | 56.588 | 5.659 | — → — |
| `bare/bls-fp-mul/montgomery` | full_subtract_512 | kernel | 1 | 1 | 1,177.769 | 1,121.181 | 56.588 | 5.659 | — → — |
| `bare/bls-fp-sub/canonical` | full_subtract_512 | kernel | 1 | 1 | 125.055 | 68.467 | 56.588 | 5.659 | — → — |

## 25. `blake3_compress_cv`

1 of 1 matches save WU. 0 programs newly fit their budget. [Score](../METHOD.md#impact-score) = 2 × 12,906.0855 = 25,812.1710.

| Reference → implementation when different | Frontend | Scope | Sites | Calls | Before | After | Saved | Weighted | Fit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `crypto-blake3-tree-hash` | blake3_compress_cv | kernel | 1 | 33 | 139,215.660 | 10,154.805 | 129,060.855 | 12,906.086 | no → no |

## 26. `ripemd160_compress`

5 of 5 matches save WU. 0 programs newly fit their budget. [Score](../METHOD.md#impact-score) = 3 × 5,647.466 = 16,942.398.

| Reference → implementation when different | Frontend | Scope | Sites | Calls | Before | After | Saved | Weighted | Fit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `app-htlc-hash160` | ripemd160_compress | native_full_spend | 1 | 1 | 2,546.490 | 91.070 | 2,455.420 | 2,455.420 | yes → yes |
| `app-silent-payment-output-covenant` | ripemd160_compress | native_full_spend | 1 | 1 | 4,296.691 | 1,841.271 | 2,455.420 | 2,455.420 | yes → yes |
| `xchain-ripemd160` | ripemd160_compress | kernel | 1 | 1 | 2,469.559 | 14.139 | 2,455.420 | 245.542 | yes → yes |
| `app-ark-round-refresh` | ripemd160_compress | client | 1 | 1 | 5,897.705 | 3,442.285 | 2,455.420 | 245.542 | — → — |
| `app-bip47-notification-payment-client` | ripemd160_compress | client | 1 | 1 | 69,731.129 | 67,275.709 | 2,455.420 | 245.542 | — → — |

## 27. `mod_add_512`

4 of 4 matches save WU. 0 programs newly fit their budget. [Score](../METHOD.md#impact-score) = 3 × 5,220.739 = 15,662.217.

| Reference → implementation when different | Frontend | Scope | Sites | Calls | Before | After | Saved | Weighted | Fit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `followup-bls12381-miller-double-step` | mod_add_512 | protocol_component | 1 | 157 | 160,986.668 | 141,019.408 | 19,967.260 | 4,991.815 | no → no |
| `followup-eip2537-bls12381-g1add` | mod_add_512 | protocol_component | 1 | 6 | 23,661.726 | 22,898.646 | 763.080 | 190.770 | no → no |
| `followup-bls12381-fp2-multiply` | mod_add_512 | kernel | 1 | 2 | 4,487.592 | 4,233.232 | 254.360 | 25.436 | no → no |
| `bare/bls-fp-add/canonical` | mod_add_512 | kernel | 1 | 1 | 132.568 | 5.388 | 127.180 | 12.718 | — → — |

## 28. `mod_subtract_512`

4 of 4 matches save WU. 0 programs newly fit their budget. [Score](../METHOD.md#impact-score) = 3 × 4,445.62905 = 13,336.88715.

| Reference → implementation when different | Frontend | Scope | Sites | Calls | Before | After | Saved | Weighted | Fit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `followup-bls12381-miller-double-step` | mod_subtract_512 | protocol_component | 1 | 141 | 160,986.668 | 144,113.621 | 16,873.047 | 4,218.262 | no → no |
| `followup-eip2537-bls12381-g1add` | mod_subtract_512 | protocol_component | 1 | 6 | 23,661.726 | 22,943.724 | 718.002 | 179.500 | no → no |
| `followup-bls12381-fp2-multiply` | mod_subtract_512 | kernel | 1 | 3 | 4,487.592 | 4,128.591 | 359.001 | 35.900 | no → no |
| `bare/bls-fp-sub/canonical` | mod_subtract_512 | kernel | 1 | 1 | 125.055 | 5.388 | 119.667 | 11.967 | — → — |

## 29. `lt_512`

12 of 17 matches save WU. 0 programs newly fit their budget. [Score](../METHOD.md#impact-score) = 3 × 1,664.6664 = 4,993.9992.

| Reference → implementation when different | Frontend | Scope | Sites | Calls | Before | After | Saved | Weighted | Fit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `xchain-curve-stableswap-invariant` | lt_512 | kernel | 1 | 128 | 514,052.014 | 506,331.822 | 7,720.192 | 772.019 | no → no |
| `followup-bls12381-miller-double-step` | lt_512 | protocol_component | 1 | 20 | 160,986.668 | 159,780.388 | 1,206.280 | 301.570 | no → no |
| `app-webauthn-counter-wallet` | lt_512 | native_full_spend | 1 | 3 | 10,063,358.661 | 10,063,177.719 | 180.942 | 180.942 | no → no |
| `vts-modmul-2048` | lt_512 | kernel | 1 | 16 | 77,698.390 | 76,733.366 | 965.024 | 96.502 | — → — |
| `xchain-p256-ecdsa` | lt_512 | native_full_verifier | 1 | 3 | 10,060,198.439 | 10,060,017.497 | 180.942 | 90.471 | no → no |
| `followup-eip2537-bls12381-g1add` | lt_512 | protocol_component | 1 | 6 | 23,661.726 | 23,299.842 | 361.884 | 90.471 | no → no |
| `vts-modmul-1024` | lt_512 | kernel | 1 | 8 | 27,921.468 | 27,438.956 | 482.512 | 48.251 | — → — |
| `xchain-ed25519` | lt_512 | native_full_verifier | 1 | 1 | 2,925,636.828 | 2,925,576.514 | 60.314 | 30.157 | no → no |
| `followup-bls12381-fp2-multiply` | lt_512 | kernel | 1 | 4 | 4,487.592 | 4,246.336 | 241.256 | 24.126 | no → no |
| `eprint-bn254-fp2-multiply` | lt_512 | kernel | 1 | 3 | 11,821.680 | 11,640.738 | 180.942 | 18.094 | no → no |
| `bip441-bignum-modmul` | lt_512 | kernel | 1 | 1 | 3,838.308 | 3,777.994 | 60.314 | 6.031 | yes → yes |
| `xchain-fullmath-muldiv` | lt_512 | kernel | 1 | 1 | 3,813.287 | 3,752.973 | 60.314 | 6.031 | yes → yes |

## 30. `signature_unpack`

2 of 2 matches save WU. 0 programs newly fit their budget. [Score](../METHOD.md#impact-score) = 3 × 961.659 = 2,884.977.

| Reference → implementation when different | Frontend | Scope | Sites | Calls | Before | After | Saved | Weighted | Fit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `bip340-batch-verification-4` | signature_unpack | native_full_verifier | 1 | 8 | 3,783.409 | 2,073.793 | 1,709.616 | 854.808 | no → no |
| `bip348-csfs` | signature_unpack | native_full_verifier | 1 | 1 | 408.282 | 194.580 | 213.702 | 106.851 | yes → yes |

## 31. `blake2b_compress`

1 of 1 matches save WU. 1 programs newly fit their budget. [Score](../METHOD.md#impact-score) = 3 × 463.0337 = 1,389.1011.

| Reference → implementation when different | Frontend | Scope | Sites | Calls | Before | After | Saved | Weighted | Fit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `xchain-blake2b-compress` | blake2b_compress | kernel | 1 | 1 | 4,641.718 | 11.381 | 4,630.337 | 463.034 | no → yes |

## 32. `koalabear_add`

1 of 1 matches save WU. 1 programs newly fit their budget. [Score](../METHOD.md#impact-score) = 2 × 638.2992 = 1,276.5984.

| Reference → implementation when different | Frontend | Scope | Sites | Calls | Before | After | Saved | Weighted | Fit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `crypto-poseidon2-koalabear16` | koalabear_add | kernel | 1 | 1884 | 10,947.177 | 4,564.185 | 6,382.992 | 638.299 | no → yes |

## 33. `blake2s_compress`

1 of 1 matches save WU. 1 programs newly fit their budget. [Score](../METHOD.md#impact-score) = 3 × 325.2438 = 975.7314.

| Reference → implementation when different | Frontend | Scope | Sites | Calls | Before | After | Saved | Weighted | Fit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `xchain-blake2s-compress` | blake2s_compress | kernel | 1 | 1 | 3,256.768 | 4.330 | 3,252.438 | 325.244 | no → yes |

## 34. `secp256k1_ecdsa_verify`

3 of 3 matches save WU. 0 programs newly fit their budget. [Score](../METHOD.md#impact-score) = 3 × 162.9771 = 488.9313.

| Reference → implementation when different | Frontend | Scope | Sites | Calls | Before | After | Saved | Weighted | Fit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `xchain-secp256k1-ecdsa` | secp256k1_ecdsa_verify | native_full_verifier | 1 | 1 | 245.314 | 97.153 | 148.161 | 74.080 | yes → yes |
| `app-bip174-mixed-psbt-finalizer-extractor` | secp256k1_ecdsa_verify | client | 1 | 4 | 5,679.600 | 5,086.956 | 592.644 | 59.264 | — → — |
| `app-numeric-dlc-adaptor-cet` | secp256k1_ecdsa_verify | client | 1 | 2 | 4,083.550 | 3,787.228 | 296.322 | 29.632 | — → — |

## 35. `pubkey_unpack_neg`

1 of 1 matches save WU. 0 programs newly fit their budget. [Score](../METHOD.md#impact-score) = 3 × 53.3265 = 159.9795.

| Reference → implementation when different | Frontend | Scope | Sites | Calls | Before | After | Saved | Weighted | Fit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `bip348-csfs` | pubkey_unpack_neg | native_full_verifier | 1 | 1 | 408.282 | 301.629 | 106.653 | 53.326 | yes → yes |

## 36. `mod_multiply_256`

2 of 2 matches save WU. 0 programs newly fit their budget. [Score](../METHOD.md#impact-score) = 3 × 32.5552 = 97.6656.

| Reference → implementation when different | Frontend | Scope | Sites | Calls | Before | After | Saved | Weighted | Fit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `bare/bls-fr-mul/montgomery` → `bare/bls-fr-mul/param` | mod_multiply_256 | kernel | 1 | 1 | 318.477 | 2.936 | 315.541 | 31.554 | — → — |
| `bare/bn254-fp-mul/crt` → `bare/bn254-fp-mul/param` | mod_multiply_256 | kernel | 1 | 1 | 12.947 | 2.936 | 10.011 | 1.001 | — → — |

## 37. `bls12_381_fr_multiply`

1 of 1 matches save WU. 0 programs newly fit their budget. [Score](../METHOD.md#impact-score) = 2 × 31.8058 = 63.6116.

| Reference → implementation when different | Frontend | Scope | Sites | Calls | Before | After | Saved | Weighted | Fit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `bare/bls-fr-mul/montgomery` → `bare/bls-fr-mul/param` | bls12_381_fr_multiply | kernel | 1 | 1 | 318.477 | 0.419 | 318.058 | 31.806 | — → — |

## 38. `mod_add_256`

2 of 2 matches save WU. 0 programs newly fit their budget. [Score](../METHOD.md#impact-score) = 3 × 11.644 = 34.932.

| Reference → implementation when different | Frontend | Scope | Sites | Calls | Before | After | Saved | Weighted | Fit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `bare/bls-fr-add/canonical` | mod_add_256 | kernel | 1 | 1 | 61.264 | 3.044 | 58.220 | 5.822 | — → — |
| `bare/bn254-fp-add/canonical` | mod_add_256 | kernel | 1 | 1 | 61.264 | 3.044 | 58.220 | 5.822 | — → — |

## 39. `mod_subtract_256`

2 of 2 matches save WU. 0 programs newly fit their budget. [Score](../METHOD.md#impact-score) = 3 × 10.7558 = 32.2674.

| Reference → implementation when different | Frontend | Scope | Sites | Calls | Before | After | Saved | Weighted | Fit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `bare/bls-fr-sub/canonical` | mod_subtract_256 | kernel | 1 | 1 | 56.823 | 3.044 | 53.779 | 5.378 | — → — |
| `bare/bn254-fp-sub/canonical` | mod_subtract_256 | kernel | 1 | 1 | 56.823 | 3.044 | 53.779 | 5.378 | — → — |
