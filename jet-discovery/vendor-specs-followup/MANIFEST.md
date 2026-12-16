# Follow-up external material

External material added after the frozen evidence run. It is kept outside
`vendor-specs/` because `sourceFingerprint` (src/JetDiscovery/Snapshot.hs)
hashes that tree: adding files there would invalidate the frozen run's local
audit. Everything here is data. No downloaded code is executed, and none of it
is on the Haskell or C build path.

## BN254 precompile vectors (`bn254/`)

go-ethereum precompile test data, retrieved 2026-11-09 at commit
`7272636030a9c149c1f265a70008a5f2e813531e` from
`https://raw.githubusercontent.com/ethereum/go-ethereum/<commit>/core/vm/testdata/precompiles/<file>`.
License: go-ethereum library code and test data are LGPL-3.0 (`COPYING.LESSER`
in that repository). The files are stored unmodified.

| File | Vectors | SHA-256 |
| --- | ---: | --- |
| `bn256Add.json` | 16 | `a5e6e81aceb187e41006a14583a7feebcb03060f9b9f083613271477b9091fae` |
| `bn256ScalarMul.json` | 19 | `aed562c718b07d13363748b1311614b5c709b9517a230eb86e347c78bfbdae19` |
| `bn256Pairing.json` | 14 | `1011b31345f6470ebc409b674f0f4a9318ac23e9a0fab5052aee3b77901310f1` |

`tools/bn254_vectors.py` applies the EVM calldata padding/truncation and writes
`reports/data/followup-bn254-vectors.tsv`.

## eprint metadata pages (`eprint/abstracts/`)

The full eprint metadata page (title, authors, complete abstract, keywords,
category, license) of every record that the frozen scan left as `DEFER`. They
are fetched by `tools/eprint_abstracts.py` from `https://eprint.iacr.org/<year>/<n>`,
sequentially and rate-spaced. `abstracts/manifest.json` gives each page's URL,
retrieval time, byte count and SHA-256. Pages are stored unmodified. Individual
papers keep the licenses stated on their pages; eprint states no blanket license
for its HTML.

## STARK security sources (`stark/`)

| File | Source | Revision | License | SHA-256 |
| --- | --- | --- | --- | --- |
| `ethstark-documentation-v1.2.pdf` | `https://raw.githubusercontent.com/starkware-libs/ethSTARK/0eb683bfdc9b4f85cc5254403ca032868db414f7/rescue_stark_documentation.pdf` | ethSTARK Documentation, Version 1.2, July 2023 (repository commit 2023-07-27) | repository Apache-2.0; the eprint 2021/582 listing states CC BY | `a02bd1c66a4c2f4cfa13c223ed48a9a9b565ebc5adef54f4263f479884ff09e1` |

eprint and ECCC served bot-check pages to automated requests, so the ethSTARK
document comes from StarkWare's own repository. BCIKS20 (FOCS 2020 version)
was read from NSF's public-access repository
(`https://par.nsf.gov/servlets/purl/10292832`, SHA-256
`4057d92406c43ba8ab7678546b996f7642a935cc22a6209904b84f44377d2a49`). It is IEEE-copyrighted and is not committed.

## BLS12-381 precompile vectors (`bls12381/`)

go-ethereum EIP-2537 precompile test data, retrieved 2026-12-07 at the same
commit as the BN254 vectors, `7272636030a9c149c1f265a70008a5f2e813531e`, from
`https://raw.githubusercontent.com/ethereum/go-ethereum/<commit>/core/vm/testdata/precompiles/<file>`.
License: LGPL-3.0, as above. The files are stored unmodified.

| File | Vectors | SHA-256 |
| --- | ---: | --- |
| `blsG1Add.json` | 112 | `5422535e26e76c5ce11b463db4efb8031ced35e18062348a6a63bd392c555cac` |
| `fail-blsG1Add.json` | 6 | `240555c02a269e381af81fc58cca0e4a36ef186938d8e994a56da0fd2f9a2ad1` |
| `blsPairing.json` | 106 | `163ca9fe1345bd310afe399350b008e2e649e2e0539caca5fb4e7281e1896f85` |
| `fail-blsPairing.json` | 9 | `438333fb984ac7adef12bfad2d797f32d7c2480f8eaacf21bed16ae22453bf79` |

`tools/bls12381_vectors.py` decodes the 64-byte field words and writes
`reports/data/followup-bls12381-vectors.tsv`.

## Corpus expansion sources (2026-12-08)

Added for the [corpus expansion](../reports/CORPUS-EXPANSION.md). All files are stored unmodified.

| File | Source | Revision | License | SHA-256 |
| --- | --- | --- | --- | --- |
| `rsa/rsa_pss_2048_sha256_mgf1_32_test.json` | Project Wycheproof RSASSA-PSS vectors (generatorVersion 0.8r12), as shipped in `https://github.com/apple/swift-crypto/blob/47d3869a7291f085c1fb9fb1e6d3b97a793f45c6/Tests/CryptoExtrasVectors/rsa_pss_2048_sha256_mgf1_32_test.json` | swift-crypto 4.5.1, commit `47d3869a7291f085c1fb9fb1e6d3b97a793f45c6` (copied from a local SwiftPM checkout of that commit) | Apache-2.0 (Wycheproof and swift-crypto) | `851ec4914bc2330b21b98416d650a1a5f409760c02b094e21001cad43ca35777` |
| `pq-params/mayo-c_include_mayo_constants.h` | `https://github.com/PQCMayo/MAYO-C/blob/eb67d6afa1fa58c1f1cd56de39782531831a60d4/include/mayo_constants.h` | MAYO-C `main` at `eb67d6afa1fa58c1f1cd56de39782531831a60d4` | Apache-2.0 | `912d6a36a75134f9a332927417bb2099c09f480c6edfaf179316a87bc446d03a` |
| `pq-params/pqov_src_params.h` | `https://github.com/pqov/pqov/blob/7409e038d2bee2e92fed54f2566a0feb93a2cb25/src/params.h` | pqov `main` at `7409e038d2bee2e92fed54f2566a0feb93a2cb25` | CC0-1.0 or Apache-2.0 | `37246e6fb555f600df1d0865a60a8ad5c60cd8c7331103e0f81c9a827cdfe919` |
| `lightning/03-transactions.md` | `https://github.com/lightning/bolts/blob/191462825ae341f0a27098765c075f01ca9bc6c2/03-transactions.md` | bolts `master` at `191462825ae341f0a27098765c075f01ca9bc6c2` | CC-BY-4.0 | `27ffbf1ae436f257bff3f255b4d1e4d4bbf8597fb1e2533d7ff9b66f4fe38d43` |
| `lightning/07-routing-gossip.md` | same repository, `07-routing-gossip.md` | same commit | CC-BY-4.0 | `4b7cb122c9ba5c065d779671b52b9d2ec6be18cf34dddd046a8714a12af4a5c8` |
| `lightning/11-payment-encoding.md` | same repository, `11-payment-encoding.md` | same commit | CC-BY-4.0 | `c659da1bc08091f7fe691cd4ce661e578dfbe1f77a0b9cd9c53d1839010ae029` |

The PQ parameter headers are used only for parameter values (n, m, o, k, q) in
the UOV and MAYO ESTIMATE rows.
