#!/usr/bin/env python3
"""Decode the vendored EIP-2537 vectors into a TSV the Haskell tools read.

Input (data, never executed): vendor-specs-followup/bls12381/*.json, the
go-ethereum precompile test data.  EIP-2537 encodes an Fp element as 64 bytes,
big-endian, whose top 16 bytes must be zero; an Fp2 element c0 + c1*u as c0
then c1.  Coordinates are written here as the full 64-byte words in hex, so
top-byte violations survive decoding.

Output: reports/data/followup-bls12381-vectors.tsv with rows

  g1add  NAME  x1,y1,x2,y2  OUT  (OUT = x,y of the result, or ERROR:<geth error>)
  pair   NAME  k  g1x,g1y,g2x0,g2x1,g2y0,g2y1,...  RESULT (0, 1 or ERROR:<geth error>)

Length errors (wrong input sizes) cannot reach a fixed-type witness and are
listed with an empty operand field.
"""
import json
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
SRC = ROOT / 'vendor-specs-followup' / 'bls12381'
OUT = ROOT / 'reports' / 'data' / 'followup-bls12381-vectors.tsv'


def words(hexstr):
    return [hexstr[i:i + 128] for i in range(0, len(hexstr), 128)]


def main():
    rows = ['kind\tname\toperands\texpected']
    for case in json.loads((SRC / 'blsG1Add.json').read_text()):
        inp, out = case['Input'], case['Expected']
        assert len(inp) == 512 and len(out) == 256, case['Name']
        rows.append('\t'.join(['g1add', case['Name'], ','.join(words(inp)), ','.join(words(out))]))
    for case in json.loads((SRC / 'fail-blsG1Add.json').read_text()):
        inp = case['Input']
        ops = ','.join(words(inp)) if len(inp) == 512 else ''
        rows.append('\t'.join(['g1add', case['Name'], ops, 'ERROR:' + case['ExpectedError']]))
    for name, key in (('blsPairing.json', 'Expected'), ('fail-blsPairing.json', 'ExpectedError')):
        for case in json.loads((SRC / name).read_text()):
            inp = case['Input']
            ok = len(inp) % 768 == 0 and len(inp) > 0
            k = len(inp) // 768 if ok else 0
            ops = ','.join(words(inp)) if ok else ''
            if key == 'Expected':
                exp = case[key]
                assert exp in ('0' * 63 + '0', '0' * 63 + '1'), case['Name']
                exp = exp[-1]
            else:
                exp = 'ERROR:' + case[key]
            rows.append('\t'.join(['pair', case['Name'], str(k), ops, exp]))
    OUT.write_text('\n'.join(rows) + '\n')
    print(f'wrote {len(rows) - 1} rows to {OUT.relative_to(ROOT)}', file=sys.stderr)


if __name__ == '__main__':
    main()
