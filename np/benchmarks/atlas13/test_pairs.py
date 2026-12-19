"""Cross-check the archived, unscored pair-action diagnostics."""
import json
import unittest

from .pair_audit import HERE, retired, sha


class PairEvidence(unittest.TestCase):
    def test_retired(self):
        cases = {c["gbd"]: c for c in retired()}
        self.assertEqual(len(cases), 8)
        path = HERE / "pair_audit.json"
        self.assertEqual(sha(path), "73fc7944f436b915e41401401e1a1495c898ba51657b4b8b30de9255a8725a27")
        results = json.loads(path.read_bytes())["records"]
        self.assertCountEqual([c["gbd"] for c in results], cases)
        for r in results:
            self.assertFalse(r["applied"])
            self.assertGreater(r["literals"], 1_200_000)
            self.assertGreaterEqual(3 * r["slots"], 4 * cases[r["gbd"]]["m"])
            self.assertEqual(r["slots"] & (r["slots"] - 1), 0)
            self.assertTrue(0 < r["index_us"] < r["seconds"] * 1e6)
        self.assertLess(max(r["peak_kib"] for r in results), 1_800_000)

    def test_colours(self):
        path = HERE / "pair_colours.json"
        self.assertEqual(sha(path), "73164b78c4eb500b9d4f8ad3a881b0596ef712b16339efb29ec2656a3e9ed40e")
        cases = {c["gbd"]: c for c in retired()}
        data = json.loads(path.read_bytes())
        self.assertEqual(data.keys(), cases.keys())
        ambiguous = {}
        for key, result in data.items():
            self.assertTrue(0 < result["distinct"] <= cases[key]["m"])
            rounds = result["rounds"]
            self.assertTrue(1 <= len(rounds) <= 32)
            for i, (step, used, possible, large, largest, flips) in enumerate(rounds, 1):
                self.assertEqual(step, i)
                self.assertTrue(0 <= large <= possible <= used <= cases[key]["n"])
                self.assertTrue(0 <= flips <= used)
                self.assertEqual(largest == 1, possible == 0)
                self.assertEqual(largest < 3, large == 0)
            self.assertEqual(flips, 0)
            if possible:
                self.assertEqual(step, 32)
                self.assertEqual(cases[key]["family"], "sorting-networks")
                ambiguous[key[:8]] = (possible, large, largest)
        self.assertEqual(ambiguous, {"bfc825d1": (238, 36, 7), "67133027": (72284, 108, 18)})

    def test_odd_order_residual(self):
        path = HERE / "pair_odd.json"
        self.assertEqual(sha(path), "ca4c63db67f801ad54b0bdac1384022728f3531a55b223f4fde9df63c4d7fd9b")
        data = json.loads(path.read_bytes())
        colours = json.loads((HERE / "pair_colours.json").read_bytes())
        self.assertEqual(data.keys(), {k for k, v in colours.items() if v["rounds"][-1][3]})
        for key, result in data.items():
            groups, rows = result["classes"], result["rows"]
            active = {abs(x) for g in groups for x in g}
            self.assertEqual(len(active), sum(map(len, groups)))
            self.assertEqual(result["remaining"], [colours[key]["rounds"][-1][3]] + [36] * 31)
            self.assertEqual(len(active), 36)
            self.assertEqual(len(rows), {"67133027": 84, "bfc825d1": 96}[key[:8]])
            for row in rows:
                self.assertEqual(sum(abs(x) in active for x in row), 1)
            for g in groups:
                definitions = set()
                for v in map(abs, g):
                    # Check all original incident clauses. Each auxiliary
                    # equals the OR of one or three fixed input variables.
                    long, = [r for r in rows if -v in r]
                    inputs = tuple(sorted(x for x in long if x != -v))
                    self.assertIn(len(inputs), (1, 3))
                    self.assertTrue(all(x > 0 and x not in active for x in inputs))
                    self.assertCountEqual([r for r in rows if v in r], [[-x, v] for x in inputs])
                    definitions.add(inputs)
                self.assertEqual(len(definitions), 1)

    def test_large_control(self):
        ok, broken = json.loads((HERE / "pair_audit.json").read_bytes())["controls"]
        self.assertTrue(ok["applied"] and not ok["perturbed"])
        self.assertEqual((ok["m"], ok["literals"]), (2_001_040, 4_002_120))
        self.assertEqual((ok["moves"], ok["touched"], ok["additions"]), (10, 320, 1309))
        self.assertEqual((ok["variables"] - ok["n"], ok["clauses"] - ok["m"]), (123, 22))
        self.assertEqual(ok["proof_bytes"], 76685)
        self.assertEqual(ok["proof"], "6249478e14701e480d7ed7ded99a061caab3f1d20ed1277aa3ebd8019772a2ed")
        self.assertTrue(broken["perturbed"] and not broken["applied"])
        self.assertEqual(broken["literals"], ok["literals"] + 2)
        self.assertNotIn("proof", broken)
