# How the Simplicity jet ranking works

[Ranking](RANKING-IMPACT-ONLY.md) · [Program results](impact/projects.md) · [Input data](data/impact/) · [Calculation](../tools/rank_impact.py)

## Current ranking

How much would one proposed jet reduce a program’s worst-case execution cost? A jet replaces a matching expression with a
native operation. The study measures existing costs and estimates the cost
with each candidate separately, in weight units (WU).

| Population | Total | Counting rule |
|---|---:|---|
| Measured entries | 305 | 157 original programs, 76 Bitcoin ports and 72 additional implementations and tests |
| Entries eligible for ranking | 280 | Exclude 21 diagnostic checks and 4 pairing size tests |
| Distinct programs | 253 | Count related implementations once, including kernels and clients |
| Candidate families | 39 | Test 40 candidate specifications and group the two WOTS variants together |

The [matrix](data/impact/candidate-impact.tsv) contains all 305 × 40 comparisons.
“Program” in the ranking means one distinct workload. A repository can contain
several programs. The [coverage report](impact/projects.md) separates those counts.

### Programs benefiting and WU saved

1. **Find a match.** Existing Bitcoin jets take priority. The [matcher](../followup/src/JetDiscovery/Followup/ImpactGraph.hs) checks typed expressions against candidate specifications, then recomputes types and the most expensive execution path after substitution.
2. **Choose a reference.** For equivalent new implementations, compare the cheapest existing version with the cheapest version using the candidate. The original study grouped some related but different programs. For those groups, keep the largest saving measured within one program.
3. **Count a benefit.** Subtract the new cost from the reference cost. A positive difference counts once per program and family. A match on a cheaper branch may leave the total unchanged. Repeated calls already contribute to the cost.
4. **Summarize.** Divide total WU saved by the number of benefiting programs for the average. The median is the middle saving, or the mean of the two middle savings. Both give each benefiting program equal weight. The table rounds to whole WU.

For example, `full_add_256` saves an estimated 20,239,139.820 WU across 62
programs. The average is 326,438 WU and the median is 280 WU. Three programs
account for 90% of the savings. [Individual contributions](data/impact/selected.tsv)

### Impact score

**Score = generality × Σ (positive WU saved per program × context weight)**

The score orders families. The [policy](data/impact/policy.json) gives more
weight to complete applications and rewards expected reuse. These are judgments.

| Context | Weight |
|---|---:|
| Spend condition | 1 |
| Full verifier | 0.5 |
| Protocol component | 0.25 |
| Kernel, client or observed port | 0.1 |

Generality is 3 for broader reuse and 2 for more specialized operations.
For `full_add_256`, 12,687,177.513 weighted WU × 3 gives 38,061,532.539 points.
Exact scores determine rank, with ties broken by name. Budget outcomes and engineering
effort have no effect on rank.

The shortlist ends at #16 because the score falls 69% at #17. All 39 remain
in the ranking. To measure the shortlist’s reach, count each program once if
any listed family helps it. Savings can overlap and cannot be added across jets.

## Budgets and limits

A program newly fits if its reference cost exceeds its budget and its estimated
cost with one jet falls to or below that budget. Program and witness sizes stay fixed. The budget is 50 WU plus the serialized witness stack size in bytes,
capped at 4,000,050 WU. The original [budget model](ORIGINAL-METHOD.md#budget-open-question)
explains the assumptions. Clients, observed ports and unsized kernels have no fit test.

The [combined scenario](impact/programs.md) applies all matching candidates together.
The [Groth16 and KZG projections](impact/models.md) use a separate 400 kWU transaction
reference and contribute no ranking points. Estimated execution savings alone
cannot establish transaction feasibility or adoption.

## Sensitivity

The [sensitivity table](impact/sensitivity.md) changes one assumption at a time.

| Column | Change from the main ranking |
|---|---|
| Original | Test the current candidate set on the 157 original programs |
| No pairing / Ten pairs | Omit EIP-197 or replace the one-pair reference with ten pairs |
| One P-256 | Keep WebAuthn and omit the standalone P-256 verifier |
| No ports / Native | Omit observed ports or keep only full spends and verifiers |
| Flat | Set every generality multiplier to 1 |
| Largest delta | Count the biggest saving even if the baseline implementation is slower |
| C prices | Apply every available benchmark price with path counts held fixed |

The main [price schedule](data/impact/prices.tsv) updates five original arithmetic
prices using C benchmarks and adds 17 estimates. Other prices retain the original
assumptions, including the WOTS caller profile. The C price comparison may
overstate savings if the worst path changes.

## Reproduce the current analysis

From `jet-discovery/`, run `python3 -B tools/rank_impact.py` to regenerate the reports,
add `--check` to verify them, or run `python3 -B tools/test_rank_impact.py` for tests.
To repeat the measurement scan, first [compile the observed programs](CORPUS-EXPANSION.md#reproduce) locally. In the Nix shell, run `cabal build all`, then
`python3 -B tools/measure_impact.py --resume` and regenerate the reports.

## Original publication

[Original method and audit](ORIGINAL-METHOD.md) · [Original results](RECOMMENDATIONS.md) · [Current run manifest](data/impact/manifest.json)

The original 157 programs passed 2,698 archived vector tests. The expanded scan
measured 193 entries directly. It reused 112 verified checkpoints after screening
every native node for possible new or repriced matches. Use `--checkpoints` in
the original checkout to repeat this optimization.

## Biases and limits

The corpus reflects the selected programs and implementations. The 76 ports
use stand-ins for Elements-only operations. All 293 available reference costs
agreed with the scan. Twelve new variants lacked independent reference costs.
See [original study limits](ORIGINAL-METHOD.md#biases-and-limits).
