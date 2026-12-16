#!/usr/bin/env python3
"""ESTIMATE the cost of BLS12-381 Groth16 and KZG (EIP-4844) verifiers per route.

Inputs (all recorded in the repository or in the cited external data):
  * reports/data/followup-zk-routes.tsv and followup-zk-routes-proposal.tsv: measured bare-arrow costs of the
    BLS12-381 Fp multiply, add and Miller doubling step on each route;
  * simple-groth16 (BlockstreamResearch/simple-groth16, commit f15fee08,
    docs/benchmarks.md, Elements cost model): measured BN254 Groth16 parts
    and F_p building blocks, copied below as data.

Two methods, both ESTIMATEs:
  A. relations at z (simple-groth16's technique). Re-count the BN254 parts
     for the BLS12-381 loop (63 doublings + 5 additions instead of 65 + 23),
     then multiply the BN254-equivalent cost by the ratio of the route's BLS
     Fp cost to simple-groth16's BN254 F_p cost. The split of simple-groth16's
     cost between products and additions is not published, so the result is a
     range: low = every mWU scales like the cheaper of the two ratios, high =
     like the dearer.
  B. tower arithmetic, measured: 68 x the measured Miller doubling step is a
     lower bound for ONE pair's Miller loop (addition steps priced as
     doublings, no final exponentiation, no further pairs).

Run from jet-discovery/: python3 -B tools/zk_bls_estimate.py > reports/data/followup-bls12381-zk-estimate.tsv
"""
import csv
import sys

ROUTES = ["reports/data/followup-zk-routes.tsv", "reports/data/followup-zk-routes-proposal.tsv"]

# simple-groth16 BN254 Groth16, one public input (mWU, Elements model).
SG = {
    "loop_steps": 34.1e6, "loop_passing": 4.0e6, "public_input": 5_664_636,
    "end": 2_676_830, "setup": 2_061_315, "witness_io": 29_822, "binding": 25_496,
    "dbl": 315_253, "dbl_committed": 473_513, "add_committed": 497_433,
    "n_dbl": 51, "n_dbl_committed": 14, "n_add": 23,
    "fp_mul": 13_241, "fp_add": 2_579,
    "tx_wu": 53_308, "witness_bytes": 18_432, "program_bytes": 34_147,
}
TX_LIMIT_WU = 400_000
BLS_DBL, BLS_ADD = 63, 5      # |x| = 0xd201000000010000: 64 bits, Hamming weight 6
BN_STEPS = SG["n_dbl"] + SG["n_dbl_committed"] + SG["n_add"]
BLS_STEPS = BLS_DBL + BLS_ADD

ROUTE_ROWS = [  # label, mul (form, route), add (form, route), Miller step (form, route)
    ("existing jets (Montgomery)", ("montgomery", "existing"), ("canonical", "existing"), ("montgomery", "existing")),
    ("raw u512 family", ("montgomery", "u512"), ("canonical", "u512"), ("montgomery", "u512")),
    ("mod_multiply_512 + mod_add/sub_512", ("param", "modmul-512+addsub"), ("canonical", "modmul-512+addsub"), ("param", "modmul-512+addsub")),
    ("bls12_381_fp_multiply + mod_add/sub_512", ("specific", "bls-fp+addsub"), ("canonical", "modmul-512+addsub"), ("specific", "bls-fp+addsub")),
    ("proposed u256+u512 sets (Montgomery)", ("montgomery", "proposal"), ("canonical", "proposal"), ("montgomery", "proposal")),
    ("proposed sets + div_mod_1024 (plain reduction)", ("param", "proposal+div1024"), ("canonical", "proposal+div1024"), ("param", "proposal+div1024")),
    ("proposed sets + div_mod_1024 + mod_add/sub", ("param", "proposal+div1024+addsub"), ("canonical", "proposal+div1024+addsub"), ("param", "proposal+div1024+addsub")),
]


def load():
    t = {}
    for path in ROUTES:
        with open(path) as f:
            for r in csv.DictReader(f, delimiter="\t"):
                t[(r["kernel"], r["form"], r["route"])] = int(r["mwu"])
    return t


def bn_equivalent(kzg):
    """BN254-equivalent mWU of the BLS12-381 verifier's parts (method A)."""
    avg_dbl = (SG["n_dbl"] * SG["dbl"] + SG["n_dbl_committed"] * SG["dbl_committed"]) / (SG["n_dbl"] + SG["n_dbl_committed"])
    measured_steps = SG["n_dbl"] * SG["dbl"] + SG["n_dbl_committed"] * SG["dbl_committed"] + SG["n_add"] * SG["add_committed"]
    other_steps = SG["loop_steps"] - measured_steps          # unattributed step overhead, scaled by step count
    loop = BLS_DBL * avg_dbl + BLS_ADD * SG["add_committed"] + (other_steps + SG["loop_passing"]) * BLS_STEPS / BN_STEPS
    fixed = SG["public_input"] + SG["end"] + SG["setup"] + SG["witness_io"] + SG["binding"]
    if kzg:
        # y*G1 is a fixed-base G1 multiplication (one public-input term) and
        # z*G2 a fixed-base G2 multiplication, priced as 3 such terms (Fp2 work).
        fixed += 3 * SG["public_input"]
    return loop + fixed


def main():
    t = load()
    w = sys.stdout.write
    w("# ESTIMATE, method in tools/zk_bls_estimate.py. mWU unless stated; WU = mWU/1000.\n")
    w("\t".join(["verifier", "route", "bls_fp_mul_mwu", "bls_fp_add_mwu", "mul_ratio", "add_ratio",
                 "bn_equivalent_mwu", "low_wu", "high_wu", "fits_400kwu"]) + "\n")
    for kzg, name in ((False, "groth16-relations-at-z"), (True, "kzg-eip4844-relations-at-z")):
        bn = bn_equivalent(kzg)
        for label, mk, ak, _ in ROUTE_ROWS:
            mul = t[("bls-fp-mul",) + mk]
            add = t[("bls-fp-add",) + ak]
            rm, ra = mul / SG["fp_mul"], add / SG["fp_add"]
            lo, hi = bn * min(rm, ra) / 1000, bn * max(rm, ra) / 1000
            fits = "yes" if hi <= TX_LIMIT_WU else ("no" if lo > TX_LIMIT_WU else "depends")
            w("\t".join([name, label, str(mul), str(add), f"{rm:.3f}", f"{ra:.3f}", f"{bn:.0f}",
                         f"{lo:.0f}", f"{hi:.0f}", fits]) + "\n")
    for label, _, _, sk in ROUTE_ROWS:
        step = t[("bls-miller-double-step",) + sk]
        lb = BLS_STEPS * step / 1000
        w("\t".join(["one-pair-miller-loop-tower-lower-bound", label, "", "", "", "", "",
                     f"{lb:.0f}", "", "no" if lb > TX_LIMIT_WU else "lower bound only"]) + "\n")
    # Witness bytes: field elements grow from 32 to 48 bytes.
    w(f"# size: simple-groth16 BN254 tx {SG['tx_wu']} WU; BLS12-381 ESTIMATE x1.5 (48- vs 32-byte elements) "
      f"= {SG['tx_wu'] * 1.5:.0f} WU before padding; padding may raise the budget to the {TX_LIMIT_WU} WU standard limit.\n")


if __name__ == "__main__":
    main()
