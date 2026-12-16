"""Regression checks for the current (independent of publication) ranking."""
import csv
import json
import re
from decimal import Decimal
import unittest

from rank_impact import budget, rank, load, render, project_coverage, OUT


class ImpactTests(unittest.TestCase):
    def test_selection(self):
        policy = {
            "context_weights": {"kernel": 0.1},
            "candidates": {n: {"family": "chain", "generality": 3} for n in ("a", "b")},
        }
        programs = {
            i: dict(base=base, group="example", role="score", scope="kernel",
                    budget=1, source="field")
            for i, base in (("fast", 2000), ("slow", 20000))
        }
        cells = {
            ("fast", "a"): (1000, 0, 1),  # branch switch
            ("fast", "b"): (2000, 0, 0),
            ("slow", "a"): (1200, 500, 1),
            ("slow", "b"): (800, 2, 1),
        }
        results, selected, _ = rank(policy, programs, cells)
        self.assertEqual(results[0]["score"], Decimal("0.36"))
        self.assertEqual(len(selected), 1)
        self.assertEqual(selected[0]["reference"], "fast")
        self.assertTrue(selected[0]["fit_change"])
        cells["slow", "b"] = (2400, 3, 1)
        results, selected, _ = rank(policy, programs, cells)
        self.assertEqual(results[0]["score"], Decimal("0.30"))
        self.assertEqual(selected[0]["occurrences"], 0)
        cells["fast", "a"] = (2400, 2, 1)
        self.assertEqual(rank(policy, programs, cells)[0][0]["score"], Decimal("0.24"))
        cells["slow", "a"] = (2100, 1, 1)
        self.assertEqual(rank(policy, programs, cells)[1], [])

    def test_project_coverage(self):
        compiled = [dict(repo="a", path="one", cmr="shared", dup_of=""),
                    dict(repo="b", path="two", cmr="shared", dup_of="a/one")]
        hit = dict(program="simf/a/one", scope="observed_port", matched_nodes=1, family="jet")
        rows = [hit, hit, dict(hit, family="other", matched_nodes=0), dict(hit, scope="kernel")]
        self.assertEqual(project_coverage(compiled, rows), {"jet": {"a", "b"}})

    def test_budget(self):
        self.assertEqual(budget(335, 512), 226)
        self.assertEqual(budget(253*8, 1) - budget(252*8, 1), 3)
        self.assertEqual(budget(10**9, 1), 4000050)

    def test_coverage(self):
        policy, programs, cells, _ = load()
        main, selected, groups = rank(policy, programs, cells)
        self.assertEqual(len(main), 39)
        self.assertEqual(len(groups), 253)
        self.assertEqual(len({(r["family"], r["group"]) for r in selected}), len(selected))
        self.assertEqual(groups["bn254-pairing"], ["bn254-pairing-1"])
        self.assertEqual(len(cells), len(policy["candidates"]) * len(programs))
        self.assertEqual(programs["bn254-pairing-10"]["base"], 100285902828)
        self.assertEqual(cells["pq-shrincs-stateless", "sha256_wots_chain_16_fixed"][1], 175)
        self.assertEqual(cells["app-stableswap-pool-transition", "multiply_128"][1], 1536)
        self.assertEqual(cells["bip340-batch-verification-4", "signature_unpack"][1], 8)

    def test_shortlist(self):
        files = render()
        manifest = json.loads(files[OUT/"manifest.json"])
        self.assertEqual(manifest["shortlist"], {"families":16, "programs":75, "newly_fit":20})
        self.assertEqual((manifest["benefiting_programs"], manifest["programs_newly_fit"]), (88,25))
        report = files[OUT.parent.parent/"RANKING-IMPACT-ONLY.md"]
        self.assertEqual([int(x) for x in re.findall(r"^\| (\d+) \|", report, re.M)], list(range(1,40)))
        draft = files[OUT.parent.parent/"impact/summary.md"]
        self.assertNotRegex(draft, r"(?i)\b(we|our|us)\b")
        self.assertEqual(len(re.findall(r"^ *\d+  \w+", draft, re.M)), 16)
        for name in ("gmax", "BIPs", "SHRINCS", "STARK", "ePrint", "Ethereum", "Solana"):
            self.assertIn(name, draft)

    def test_reports(self):
        files = render()
        self.assertIn(OUT/"manifest.json", files)
        coverage = list(csv.DictReader(files[OUT/"projects.tsv"].splitlines(), delimiter="\t"))
        add = next(row for row in coverage if row["family"] == "full_add_256")
        self.assertEqual((add["entries_saving"], add["original_saving"], add["saving_groups"]),
                         ("102", "43", "62"))
        self.assertEqual((add["programs_benefiting"], add["programs_total"]), ("62", "253"))
        self.assertEqual(Decimal(add["average_wu_saved"]), Decimal("20239139.820") / 62)
        self.assertEqual(Decimal(add["median_wu_saved"]), Decimal("279.900"))
        for path, text in files.items():
            self.assertEqual(path.read_bytes(), text.encode(), str(path))


if __name__ == "__main__":
    unittest.main()
