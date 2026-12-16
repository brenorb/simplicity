#!/usr/bin/env python3
"""Summarise the observed-SimplicityHL cohort for reports/CORPUS-EXPANSION.md.

Usage:
  python3 tools/observed_simf_summary.py

Reads reports/data/observed-simf-programs.tsv (compile results),
reports/data/observed-simf-measure.tsv (tools/ObservedSimfMeasure.hs output)
and reports/data/corpus-expansion/observed-suites.tsv (the authors' test
suites, one row per repository), and prints markdown tables: one row per
distinct program, then per-repository totals.
"""
import csv
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BUDGET_MAX = 4_000_050


def cs(n):
    return 1 if n < 253 else 3 if n <= 0xffff else 5


def fixed_stack_budget(prog_bits, wit_bits):
    lens = [(prog_bits + 7) // 8, (wit_bits + 7) // 8, 32, 33]
    return cs(4) + sum(cs(n) + n for n in lens) + 50


def main():
    progs = list(csv.DictReader(open(ROOT / 'reports/data/observed-simf-programs.tsv'), delimiter='\t'))
    meas = {(r['repo'], r['path']): r for r in csv.DictReader(open(ROOT / 'reports/data/observed-simf-measure.tsv'), delimiter='\t')}
    suites = {r['repo']: r for r in csv.DictReader(open(ROOT / 'reports/data/corpus-expansion/observed-suites.tsv'), delimiter='\t')}
    print('| Repository | Program | Compiler | Elements WU | Bitcoin WU | % BUDGET_MAX | Fixed-stack | Stand-ins | Heaviest jets | Authors\' suite |')
    print('| --- | --- | --- | ---: | ---: | ---: | --- | ---: | --- | --- |')
    for p in progs:
        if p['status'] != 'compiled' or p['dup_of']:
            continue
        m = meas.get((p['repo'], p['path']))
        if not m or 'DECODE_ERROR' in m.get('cmr_ok', ''):
            print(f"| {p['repo']} | `{p['path']}` | {p['compiler']} | decode error | | | | | | |")
            continue
        btc = int(m['bitcoin_mwu']) / 1000
        el = int(m['elements_mwu']) / 1000
        budget = fixed_stack_budget(int(m['program_bits']), int(m['witness_bits']))
        fit = 'fits' if btc <= budget else f'deficit {btc - budget:,.0f}'
        top = ', '.join(t.split('=')[0] for t in m['top_jets'].split(';')[:3] if t)
        s = suites.get(p['repo'], {}).get('result', 'no suite run')
        print(f"| {p['repo']} | `{p['path']}` | {p['compiler']} | {el:,.3f} | {btc:,.3f} | {100 * btc / BUDGET_MAX:.3f} | {fit} | {m['standins'].split(':')[0]} | {top} | {s} |")
    print()
    print('| Repository | Files | Compiled | Distinct | Library modules | Generated copies | Compile errors |')
    print('| --- | ---: | ---: | ---: | ---: | ---: | ---: |')
    repos = []
    for p in progs:
        if p['repo'] not in repos:
            repos.append(p['repo'])
    for repo in repos:
        rs = [p for p in progs if p['repo'] == repo]
        c = lambda st: sum(1 for p in rs if p['status'] == st)
        print(f"| {repo} | {len(rs)} | {c('compiled')} | {sum(1 for p in rs if p['status'] == 'compiled' and not p['dup_of'])} | {c('library_module')} | {c('generated_copy')} | {c('compile_error')} |")


if __name__ == '__main__':
    main()
