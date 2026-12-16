#!/usr/bin/env python3
"""Compile every observed SimplicityHL program and record it as data.

Usage:
  python3 tools/observed_simf_compile.py --simc-dir DIR [--src ~/code/PROJECTS/BLOCKSTREAM]

DIR holds one patched compiler per SimplicityHL version, at
DIR/simc-<version>. Each is that version's `simc` (crates.io source, or the
local SimplicityHL clone at 56e8f39e for 0.9.0) with one change: a parameter
without an `--args` value gets the zero value of its declared type, so
contracts compile without deployment arguments. Each repository is compiled
with the SimplicityHL version its Cargo.lock pins (PINNED below), so the
measured program is the one its own tests exercise; repositories without a
lock file use 0.9.0. A file the pinned compiler rejects falls back to 0.9.0,
and the `compiler` column says which one produced the row. Static cost and the sub-DAG
structure depend only on types. See reports/CORPUS-EXPANSION.md for how it is
built. The source repositories are read-only: simc only reads them.

Writes reports/data/observed-simf-programs.tsv: one row per source file,
including generated copies and files that fail to compile, with the program
bytes (base64) and CMR of each compiled file. Rows with equal CMR are the same
program; the first is the canonical one (`dup_of` names it for the others).
"""
import argparse, hashlib, json, os, subprocess, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / 'reports/data/observed-simf-programs.tsv'

REPOS = {
    # repo: (short name, id of a dependency layout below)
    'simplicity-contracts': 'contracts',
    'simplicity-lending': 'lending',
    'simplicity-prediction-market': 'prediction',
    'simplicity-native-multisig': 'multisig',
    'simplicityhl-std': 'std',
    'smplx': 'smplx',
    'simplicity-demo': 'demo',
    'hello_simplicity': 'hello',
    'price-oracle-research': 'oracle',
}


def git_head(path):
    try:
        return subprocess.run(['git', '-C', str(path), 'rev-parse', 'HEAD'], capture_output=True, text=True, check=True).stdout.strip()
    except subprocess.CalledProcessError:
        return 'no-git-history'


# SimplicityHL version in each repository's Cargo.lock.
PINNED = {
    'simplicity-contracts': '0.6.0',
    'simplicity-lending': '0.5.0',
    'simplicity-native-multisig': '0.5.0',
    'simplicity-prediction-market': '0.8.0',
    'simplicityhl-std': '0.7.2',
    'smplx': '0.7.2',
}
LATEST = '0.9.0'
FEATURES = {'0.5.0': [], '0.6.0': ['imports'], '0.7.2': ['imports', 'enums'], '0.8.0': ['imports', 'enums'],
            '0.9.0': ['imports', 'enums', 'raw_hash']}


def adapt(args, version):
    """Drop options a compiler version does not have."""
    out = []
    i = 0
    while i < len(args):
        a = args[i]
        if a == '-Z':
            if args[i + 1] in FEATURES[version]:
                out += args[i:i + 2]
            i += 2
            continue
        if a == '--project-root' and version in ('0.5.0', '0.6.0'):
            i += 2
            continue
        if a == '--dep' and version == '0.5.0':
            i += 2
            continue
        out.append(a)
        i += 1
    return out


def compile_args(src, repo, rel):
    """Return (extra simc arguments, project root) for one file."""
    std = src / 'simplicityhl-std/simf'
    oracle = src / 'price-oracle-research/contracts/simf'
    flags = ['-Z', 'imports', '-Z', 'enums', '-Z', 'raw_hash']
    path = src / repo / rel
    if repo == 'simplicityhl-std':
        return flags + ['--project-root', str(std)], std
    if repo == 'simplicity-prediction-market':
        return flags + ['--dep', f'std={std}', '--dep', f'oracle={oracle}', '--dep', f'{oracle}:std={std}'], path.parent
    if repo == 'price-oracle-research':
        return flags + ['--dep', f'std={std}', '--project-root', str(oracle)], oracle
    if repo == 'smplx' and rel.startswith('fixtures/'):
        fx = src / 'smplx/fixtures'
        merkle = fx / 'deps/merkle/simf'
        math = fx / 'deps/math/simf'
        return flags + ['--dep', f'merkle={merkle}', '--dep', f'base_math={math}', '--dep', f'{merkle}:math={math}',
                        '--dep', f'std={std}'], path.parent
    return flags, path.parent


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--simc-dir', required=True)
    ap.add_argument('--src', default=str(Path.home() / 'code/PROJECTS/BLOCKSTREAM'))
    a = ap.parse_args()
    src = Path(a.src)
    rows = []
    by_cmr = {}
    for repo, short in REPOS.items():
        base = src / repo
        commit = git_head(base)
        files = sorted(p for p in base.rglob('*.simf') if '/target/' not in str(p) and '/node_modules/' not in str(p))
        for p in files:
            rel = str(p.relative_to(base))
            text = p.read_bytes()
            sha = hashlib.sha256(text).hexdigest()
            has_main = b'fn main' in text
            args, root = compile_args(src, repo, rel)
            row = dict(repo=repo, short=short, commit=commit, path=rel, source_sha256=sha,
                       status='', error='', compiler='', cmr='', program_b64='', params='', dup_of='')
            if '/artifacts/' in rel:
                # Generated copies written by the Simplex build step; their source is elsewhere in the repo.
                row['status'] = 'generated_copy'
                rows.append(row)
                continue
            if not has_main:
                row['status'] = 'library_module'
                rows.append(row)
                continue
            version = PINNED.get(repo, LATEST)
            r = subprocess.run([str(Path(a.simc_dir) / f'simc-{version}'), '--json', *adapt(args, version), str(p)],
                               capture_output=True, text=True, cwd=root)
            if (r.returncode != 0 or not r.stdout.strip()) and version != LATEST:
                version = LATEST
                r = subprocess.run([str(Path(a.simc_dir) / f'simc-{version}'), '--json', *args, str(p)],
                                   capture_output=True, text=True, cwd=root)
            row['compiler'] = version
            params = [l.split()[1] for l in r.stderr.splitlines() if l.startswith('param ')]
            if r.returncode != 0 or not r.stdout.strip():
                err = ' '.join(l.strip() for l in r.stderr.splitlines() if l.strip() and not l.startswith(('param ', 'Warning')))[:300]
                row.update(status='compile_error', error=err)
                rows.append(row)
                continue
            out = json.loads(r.stdout)
            row.update(status='compiled', cmr=out['cmr'], program_b64=out['program'], params=','.join(sorted(params)))
            if out.get('compiler_version', version) != version:
                raise SystemExit(f'{rel}: compiler reports {out.get("compiler_version")}, expected {version}')
            if out['cmr'] in by_cmr:
                row['dup_of'] = by_cmr[out['cmr']]
            else:
                by_cmr[out['cmr']] = f'{repo}/{rel}'
            rows.append(row)
    cols = ['repo', 'commit', 'path', 'compiler', 'source_sha256', 'status', 'cmr', 'dup_of', 'params', 'error', 'program_b64']
    with open(OUT, 'w') as f:
        f.write('\t'.join(cols) + '\n')
        for r in rows:
            f.write('\t'.join(str(r[c]).replace('\t', ' ') for c in cols) + '\n')
    write_inventory()
    st = {}
    for r in rows:
        st[r['status']] = st.get(r['status'], 0) + 1
    print(f'{len(rows)} files; ' + ', '.join(f'{k} {v}' for k, v in sorted(st.items())) +
          f'; {len(by_cmr)} distinct compiled programs')


def write_inventory():
    """Publish source metadata without compiled programs or compiler diagnostics."""
    fields = ['repo', 'commit', 'path', 'compiler', 'source_sha256', 'status', 'cmr', 'dup_of']
    import csv
    with OUT.open(newline='') as src, OUT.with_name('observed-simf-inventory.tsv').open('w', newline='') as dst:
        writer = csv.DictWriter(dst, fields, delimiter='\t', lineterminator='\n', extrasaction='ignore')
        writer.writeheader()
        writer.writerows(csv.DictReader(src, delimiter='\t', quoting=csv.QUOTE_NONE))


if __name__ == '__main__':
    main()
