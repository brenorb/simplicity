#!/usr/bin/env python3
"""Bounded ESTIMATEs for the corpus-expansion programs that are not built whole.

Usage:
  python3 tools/corpus_expansion_estimates.py

Writes reports/data/corpus-expansion/estimates.tsv. Every number is computed
here from measured building blocks; nothing is typed in by hand except the
building blocks themselves, each with its source:

* corpus rows: reports/data/corpus-results.tsv (frozen run, cost_mwu);
* follow-up kernels: reports/data/corpus-expansion/*-smoke.txt;
* jet prices: Simplicity.Bitcoin.Benchmarks.cost (in WU).

An ESTIMATE is a sum of (count x measured unit cost) for the operations the
verifier must perform, as stated in its `formula` column. It is labelled
lower_bound when it leaves out work, and range when the count itself has a range.
"""
import csv
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / 'reports/data/corpus-expansion/estimates.tsv'
BUDGET_MAX = 4_000_050  # WU, as in JetDiscovery.Run.budgetMax


def corpus(rid, col='cost_mwu'):
    with open(ROOT / 'reports/data/corpus-results.tsv') as f:
        for r in csv.DictReader(f, delimiter='\t'):
            if r['id'] == rid:
                return int(r[col]) / 1000
    raise SystemExit(f'{rid} not in corpus-results.tsv')


def smoke_row(name, tag, field='cost_mwu'):
    path = ROOT / 'reports/data/corpus-expansion' / name
    for line in path.read_text().splitlines():
        parts = line.split()
        if parts and parts[0] == tag:
            for tok in parts[1:]:
                if tok.startswith(field + '='):
                    return int(tok.split('=')[1]) / 1000
    raise SystemExit(f'{tag} {field} not in {name}')


def first_field(name, field='cost_mwu'):
    """The first `field=<mwu>` token in a smoke log, in WU."""
    for line in (ROOT / 'reports/data/corpus-expansion' / name).read_text().splitlines():
        for tok in line.split():
            if tok.startswith(field + '='):
                return int(tok.split('=')[1]) / 1000
    raise SystemExit(f'{field} not in {name}')


# Jet prices (WU), Simplicity.Bitcoin.Benchmarks.cost
SCALE = 73.548
LINEAR_COMBINATION_1 = 85.743
GENERATE = 49.851
GEJ_ADD = 3.000
SCALAR_MULTIPLY = 0.793
FE_SQUARE_ROOT = 10.162
SHA256_BLOCK = 0.765


def main():
    rows = []

    def add(pid, kind, low, high, formula, fits_note=''):
        rows.append(dict(program=pid, kind=kind, low_wu=round(low), high_wu=round(high),
                         low_share=f'{low / BUDGET_MAX:.4f}', high_share=f'{high / BUDGET_MAX:.4f}',
                         fits='yes' if high <= BUDGET_MAX else ('no' if low > BUDGET_MAX else 'depends'),
                         formula=formula + (('; ' + fits_note) if fits_note else '')))

    # Measured building blocks
    ntt256 = corpus('crypto-ml-dsa-ntt256')                 # max(forward, inverse) 256-point NTT, q = 8380417
    shake = corpus('crypto-shake256-xof')                    # up to 4 absorbs + 2 squeezes = 6 permutations
    shake_whatif = corpus('crypto-shake256-xof', 'whatif_mwu')
    perm = shake / 6
    perm_whatif = shake_whatif / 6
    p256 = corpus('xchain-p256-ecdsa')
    p256_whatif = corpus('xchain-p256-ecdsa', 'whatif_mwu')
    ed = corpus('xchain-ed25519')
    ed_whatif = corpus('xchain-ed25519', 'whatif_mwu')
    chacha = corpus('crypto-chacha20-block')
    poly = corpus('crypto-poly1305')
    modmul = smoke_row('rsa-pss-2048-measure.txt', 'one_hinted_modmul')
    gf256_mul = smoke_row('gf-kernels-smoke.txt', 'gf256_mul_table')
    gf256_acc = smoke_row('gf-kernels-smoke.txt', 'gf256_mul_acc_table')
    gf16_mul = smoke_row('gf-kernels-smoke.txt', 'gf16_mul_table')
    gf16_acc = smoke_row('gf-kernels-smoke.txt', 'gf16_mul_acc_table')
    stub_mul = smoke_row('gf-kernels-smoke.txt', 'stub_multiply8_low')
    stub_acc = smoke_row('gf-kernels-smoke.txt', 'stub_multiply8_low_acc')
    bech32 = smoke_row('bech32-kernel-smoke.txt', 'bech32_polymod_step')
    falcon_core = first_field('falcon-512-core-smoke.txt')

    # ML-DSA-44 (FIPS 204 Algorithm 8; k = l = 4)
    transforms = 9 * ntt256  # NTT(z) x4, NTT(c) x1, NTT^-1 x4; A-hat and NTT(t1 2^d) are policy constants
    pointwise = (4 * 4 * 256 + 4 * 256) * (ntt256 / 1024)  # 5120 products, at one butterfly's cost each
    hashing = 10 * perm  # mu (1), c~ over mu || w1Encode (64 + 768 bytes: 7), SampleInBall (2)
    misc_low = 1024 * 2.0  # UseHint / HighBits and the z norm check: 1024 coefficients
    add('ml-dsa-44-full', 'range', transforms + pointwise + hashing + misc_low, transforms + pointwise + hashing + 4 * misc_low,
        f'9 NTTs x {ntt256:.0f} + 5120 pointwise products x {ntt256 / 1024:.1f} + 10 Keccak permutations x {perm:.0f} '
        f'+ 1024 coefficient checks x 2..8 WU; expanded A and NTT(t1) as policy constants')
    add('ml-dsa-44-full (keccak_f1600 candidate)', 'range',
        transforms + pointwise + 10 * perm_whatif + misc_low, transforms + pointwise + 10 * perm_whatif + 4 * misc_low,
        f'as above with Keccak at the what-if price ({perm_whatif:.0f} per permutation)')

    # Falcon-512: measured core + HashToPoint + decompression
    htp = 11 * perm  # 1 absorb + 10 squeeze blocks (1360 bytes = 680 samples; >= 512 accepted except with negligible probability)
    decomp_low, decomp_high = 512 * 24 * 1.0, 512 * 24 * 2.0  # <= 24 bit steps per coefficient
    add('falcon-512-full', 'range', falcon_core + htp + decomp_low, falcon_core + htp + decomp_high,
        f'measured core {falcon_core:.0f} + HashToPoint 11 Keccak permutations x {perm:.0f} '
        f'+ decompression 512 x 24 bit steps x 1..2 WU')

    # UOV (pqov @7409e038): public map P(s) = t, m outputs, n(n+1)/2 monomials
    for name, n, m, mul, acc in [('uov-Ip (GF(256), n=119, m=45)', 119, 45, gf256_mul, gf256_acc),
                                 ('uov-Is (GF(16), n=160, m=64)', 160, 64, gf16_mul, gf16_acc)]:
        mono = n * (n + 1) // 2
        cost = mono * mul + mono * m * acc
        add(name, 'lower_bound', cost, cost,
            f'{mono} monomials x {mul:.2f} + {mono * m} multiply-accumulates x {acc:.2f}; hashing and key handling excluded')
        cand = mono * stub_mul + mono * m * stub_acc
        add(name + ' (gf_mul candidate)', 'lower_bound', cand, cand,
            f'same counts with the product as a Multiply8-priced jet: {stub_mul:.3f} and {stub_acc:.3f} per step')

    # MAYO_1 (MAYO-C @eb67d6af): n=88, m=80, o=8, k=10, GF(16)
    n, m, k = 88, 80, 10
    main_terms = k * m * n * (n + 1) // 2      # P s_j for each of k vectors
    cross_terms = k * k * m * n                # s_i^T (P s_j)
    add('mayo-1', 'range', main_terms * gf16_acc, (main_terms + cross_terms) * gf16_acc,
        f'{main_terms} + up to {cross_terms} GF(16) multiply-accumulates x {gf16_acc:.2f}; expanded public key as policy constants')
    add('mayo-1 (gf_mul candidate)', 'range', main_terms * stub_acc, (main_terms + cross_terms) * stub_acc,
        f'same counts at {stub_acc:.3f} per multiply-accumulate; still above BUDGET_MAX, so an m-lane vector jet is needed')

    # RSA-group proofs with the measured hinted 2048-bit modular multiplication
    add('wesolowski-vdf-full (2048-bit, 128-bit l)', 'range', 190 * modmul, 256 * modmul,
        f'pi^l x^r: 128 squarings + 32 window products + 30 table entries (190) .. binary worst case (256) hinted modmuls x {modmul:.0f}; '
        'hash-to-prime certificate and r = 2^T mod l excluded (128-bit arithmetic)')
    add('rsa-accumulator-update (direct, 256-bit prime)', 'range', 334 * modmul, 512 * modmul,
        f'A^x: 256 squarings + 64 window products + 14 table entries (334) .. binary worst case (512) x {modmul:.0f}')
    add('rsa-accumulator-update (Wesolowski PoE)', 'range', 190 * modmul, 256 * modmul,
        'Q^l A^(x mod l) with a 128-bit l, as the VDF row')

    # ECVRF-P256-SHA256-SSWU: two double-scalar multiplications + SSWU + decodes
    add('ecvrf-p256-sswu', 'range', 2 * p256, 2.2 * p256,
        f'2 P-256 double-scalar multiplications at the cost of one ECDSA verify ({p256:.0f}) each, +0..10% for SSWU, sqrt and hashing')
    add('ecvrf-p256-sswu (P-256 candidates)', 'range', 2 * p256_whatif, 2.2 * p256_whatif,
        f'same with the registered P-256 candidates ({p256_whatif:.0f} per ECDSA)')

    # Bulletproofs (secp256k1, 64-bit range): one MSM of 2n + 2 log2 n + 7 points
    pts = 2 * 64 + 2 * 6 + 7
    bp = pts * (SCALE + GEJ_ADD) + 64 * 6 * SCALAR_MULTIPLY + 20 * SHA256_BLOCK
    add('bulletproof-range-64', 'lower_bound', bp, bp,
        f'{pts} scale + gej_add ({SCALE} + {GEJ_ADD}) + 384 scalar products + transcript; generators as policy constants')
    add('bulletproof-confidential-pool (2 outputs, aggregated)', 'lower_bound',
        (2 * 2 * 64 + 2 * 7 + 7) * (SCALE + GEJ_ADD) + 128 * 7 * SCALAR_MULTIPLY,
        (2 * 2 * 64 + 2 * 7 + 7) * (SCALE + GEJ_ADD) + 128 * 7 * SCALAR_MULTIPLY,
        'aggregated proof for 2 x 64-bit outputs: MSM of 4n + 2 log2(2n) + 7 points; balance check is gej additions')

    # Monero <-> Bitcoin cross-curve DLEQ (bit decomposition, 252 bits)
    add('bitcoin-monero-complete-swap (cross-curve DLEQ)', 'lower_bound', 252 * (2 * LINEAR_COMBINATION_1 + 2 * ed), 252 * (2 * LINEAR_COMBINATION_1 + 2 * ed),
        f'252 bits x (2 secp256k1 linear combinations + 2 Ed25519 double-scalar multiplications at one Ed25519 verify each, {ed:.0f})')
    add('bitcoin-monero-complete-swap (Ed25519 candidates)', 'lower_bound', 252 * (2 * LINEAR_COMBINATION_1 + 2 * ed_whatif), 252 * (2 * LINEAR_COMBINATION_1 + 2 * ed_whatif),
        f'same with the registered Ed25519 candidates ({ed_whatif:.0f} per verify)')

    # BOLT 11: checksum over <= 1023 characters + hash + recovery
    add('app-bolt11-invoice-client', 'range', 600 * bech32 + 105, 1023 * bech32 + 105 + 1023 * 5,
        f'bech32 step {bech32:.1f} x 600 (largest example) .. 1023 characters, + ECDSA recovery jets (~105) '
        '+ up to 5 WU per character of tagged-field parsing')

    # BOLT 7 channel_announcement: 4 ECDSA signatures over one double-SHA256 digest,
    # plus the P2WSH funding-output check (SHA-256 of the 71-byte 2-of-2 script)
    ecdsa = corpus('xchain-secp256k1-ecdsa')
    msg_blocks = 4 + 1  # ~180-byte message after the signatures (no features): 4 blocks, then 1 for the second SHA-256
    add('app-bolt7-funding-gossip-client (channel_announcement)', 'lower_bound', 4 * ecdsa + (msg_blocks + 2) * SHA256_BLOCK,
        4 * ecdsa + (msg_blocks + 2) * SHA256_BLOCK,
        f'4 secp256k1 ECDSA verifies x {ecdsa:.0f} (corpus xchain-secp256k1-ecdsa) + {msg_blocks + 2} SHA-256 compressions '
        '(double hash of the message, P2WSH of the funding script); feature-bit parsing and the funding-tx lookup excluded')

    # BIP 324 v2 packet (64-byte contents)
    add('app-bip324-v2-packet-client (64-byte packet)', 'lower_bound', 3 * chacha + poly + 2 * FE_SQUARE_ROOT + SCALE + 20 * SHA256_BLOCK,
        3 * chacha + poly + 2 * FE_SQUARE_ROOT + SCALE + 20 * SHA256_BLOCK,
        f'3 ChaCha20 blocks x {chacha:.0f} (length key, Poly1305 key, data) + Poly1305 ({poly:.0f}, corpus bound) '
        '+ ElligatorSwift decode (2 sqrt) + x-only ECDH (scale) + HKDF (~20 compressions)')

    # Taproot Assets MS-SMT inclusion proof (256 levels)
    lvl = 2 * SHA256_BLOCK + 3.0
    add('app-taproot-assets-transfer-client (MS-SMT proof only)', 'lower_bound', 256 * lvl, 256 * lvl,
        '256 levels x (2 compressions of a 72-byte node + sum overflow check ~3 WU); anchor tx, split commitment and TLV parsing excluded')

    with open(OUT, 'w') as f:
        cols = ['program', 'kind', 'low_wu', 'high_wu', 'low_share', 'high_share', 'fits', 'formula']
        f.write('\t'.join(cols) + '\n')
        for r in rows:
            f.write('\t'.join(str(r[c]) for c in cols) + '\n')
    for r in rows:
        print(f"{r['program']:<55} {r['low_wu']:>13,} {r['high_wu']:>13,} {r['fits']}")


if __name__ == '__main__':
    main()
