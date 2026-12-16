"""Build the extended overlay and measure independent, typed substitutions.

Run in jet-discovery after cabal build all. The optional --checkpoints path
reuses only unchanged cells of the audited original cohort. With no snapshots,
the same complete matrix can be generated directly from the program sources.
"""
import argparse
import csv
import hashlib
import json
from pathlib import Path
import re
import subprocess

DATA = Path("reports/data")
OUT = DATA / "impact"
BUILD = Path("dist-newstyle/impact")
EXE = BUILD / "measure-impact"


def read(path):
    with path.open() as f:
        return list(csv.DictReader(f, delimiter="\t"))


def write(path, header, rows):
    tmp = path.with_suffix(".tmp")
    with tmp.open("w") as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(header)
        w.writerows(rows)
    tmp.replace(path)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def build(ghc):
    BUILD.mkdir(exist_ok=True, parents=True)
    db = "dist-newstyle/packagedb/ghc-" + subprocess.check_output(
        [ghc, "--numeric-version"], text=True).strip()
    # Share the exact monomorphic arithmetic and the bare route registry.
    src = Path("followup/src/JetDiscovery/Followup/Bn254PairingDag.hs").read_text()
    (BUILD / "PairGraph.hs").write_text(src.replace(
        "module JetDiscovery.Followup.Bn254PairingDag", "module PairGraph").replace(
        "import qualified Simplicity.Bitcoin.Dag as Dag",
        "import JetDiscovery.Followup.ImpactGraph (Graph)").replace(
        "type T = Dag.JetDag J.JetType", "type T = Graph"))
    (BUILD / "KernelRoutes.hs").write_text(Path("tools/ZkRoutes.hs").read_text().replace(
        "module Main where", "module KernelRoutes where"))
    subprocess.run([ghc, "-O1", "-rtsopts", "-threaded", "-package-db", db,
                    "-package", "jet-discovery", "-ifollowup/src", "-itools",
                    "-outputdir", BUILD, "-i"+str(BUILD), "-o", EXE,
                    "tools/MeasureImpact.hs"], check=True)


def screen(prices, fingerprints):
    manifest = json.loads((DATA/"isolated-final-157-lf/manifest.json").read_text())
    snaps = Path("dist-newstyle/jet-discovery-results") / manifest["fingerprint"]
    hashes = {r["id"]: r["checkpoint_sha256"] for r in manifest["attempts"]
              if r["exit_status"] == 0 and r["id"] in manifest["targets"]}
    old_prices = {r["candidate"]: r["cost_mwu_estimate"]
                  for r in read(DATA/"candidate-prices.tsv")}
    changed = {n for n, p, _ in prices if old_prices.get(n) != p}
    old = {(r["program"], r["candidate"]): r for r in read(DATA/"candidate-impact.tsv")}
    cached, checks = {}, []
    for r in read(DATA/"corpus-results.tsv"):
        ident = r["id"]
        raw = (snaps/(ident+".snapshot")).read_bytes()
        require(hashlib.sha256(raw).hexdigest() == hashes[ident], ident)
        roots = re.findall(rb'SN \d+ \d+ "([0-9a-f]{64})"', raw)
        require(len(roots) == int(r["dag_nodes"]), ident)
        roots = {h.decode() for h in roots}
        hits = {n for n, h in fingerprints.items() if h in roots}
        previous = {n for n in old_prices if int(old[ident,n]["matched_dag_nodes"])}
        require(previous <= hits, f"native CMR screen missed {previous-hits} in {ident}")
        checks.append([ident, hashes[ident], ",".join(sorted(hits)), ",".join(sorted(hits & changed))])
        if hits & changed:
            continue
        values = []
        for n, _, _ in prices:
            row = old.get((ident,n))
            values.append(",".join(row[k] for k in ("isolated_mwu_estimate", "occurrences",
                          "matched_dag_nodes")) if n in previous else "-")
        cached[ident] = [ident, r["cost_mwu"], r["whatif_mwu"], *values]
    return cached, checks


def collect(ids, prices, fingerprints, cached, checks, measurements):
    names = [r[0] for r in prices]
    require(len(set(names)) == len(names) == 40 and set(names) == set(fingerprints), "registry")
    require(len(ids) == len(set(ids)) == 305, "unexpected corpus")
    rows = dict(cached)
    for row in measurements:
        i = row[0]
        require(len(row) == 3 + len(names) and i in ids, f"invalid measurement {i}")
        require(i not in rows or rows[i] == row, f"conflicting measurement {i}")
        rows[i] = row
    require(set(ids) == set(rows), "missing rows " + str(set(ids)-set(rows)))
    OUT.mkdir(parents=True, exist_ok=True)
    write(OUT/"prices.tsv", ["candidate","mwu","method","native_cmr"],
          ([*r, fingerprints[r[0]]] for r in prices))
    write(OUT/"screen.tsv", ["program","checkpoint_sha256","native_cmr_hits","affected_hits"], checks)
    write(OUT/"measurements.tsv", ["program","native_mwu","combined_mwu","source",*names],
          ([*rows[i][:3], "checkpoint" if i in cached else "overlay", *rows[i][3:]] for i in ids))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ghc", default="ghc")
    parser.add_argument("--checkpoints", action="store_true")
    parser.add_argument("--heap", default="64G")
    parser.add_argument("--resume", action="store_true")
    args = parser.parse_args()
    build(args.ghc)

    def lines(flag):
        return subprocess.check_output([EXE,flag], text=True).splitlines()

    ids = lines("--list")
    prices = [r.split("\t") for r in lines("--prices")]
    fingerprints = dict(r.split("\t") for r in lines("--fingerprints"))
    cached, checks = screen(prices, fingerprints) if args.checkpoints else ({}, [])
    digest = hashlib.sha256(EXE.read_bytes())
    for p in sorted(DATA.rglob("*.tsv")):
        if OUT not in p.parents:
            digest.update(p.read_bytes())
    directory = BUILD / digest.hexdigest()
    directory.mkdir(exist_ok=True)
    measured = []
    for idx, key in enumerate(ids):
        if key in cached:
            continue
        path = directory/f"{idx}.tsv"
        if not args.resume or not path.exists():
            text = subprocess.check_output([EXE, key, "+RTS", "-A16m", "-M"+args.heap,
                                            "-RTS"], text=True)
            require(text.split("\t")[0] == key, key)
            path.write_text(text)
        measured.append(path.read_text().rstrip("\n").split("\t"))
    collect(ids, prices, fingerprints, cached, checks, measured)


if __name__ == "__main__":
    main()
