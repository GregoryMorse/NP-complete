"""Cross-check the archived timed runs and strict LRAT accounting without a CNF cache."""
from itertools import product
import json
from pathlib import Path
import unittest

from np.benchmarks.atlas36.test_evidence import total
from np.tests.test_native_prefix import cost
from .run import BASELINE, INPUTS, SEEDS, sha

HERE = Path(__file__).parent
TARGETS = {"4a8285a5": (68, 67), "6c52aca5": (71, 67), "dd5fc8da": (70, 69)}


class Results(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads((HERE / "results.json").read_bytes())
        cls.cases = {c["gbd"]: c for c in json.loads(INPUTS.read_bytes())["instances"]}
        cls.graphs = {g for g, c in cls.cases.items() if c["family"] == "independent-set"}

    def test_paired(self):
        data = self.data
        self.assertEqual(data["manifest"], sha(INPUTS))
        self.assertEqual(data["prior"], BASELINE)
        self.assertEqual(data["prior"], json.loads(
            (HERE.parent / "atlas36/regression.json").read_bytes())["front"])
        expected = set(product(self.cases, ("32", "33"), range(3)))
        expected.update(product(self.graphs, ("off",), range(3)))
        rows = data["trials"]
        self.assertEqual(len(rows), 189)
        self.assertEqual(len(expected), len(rows))
        self.assertEqual({(r["gbd"], r["arm"], r["repeat"]) for r in rows}, expected)
        for rep in range(3):
            solved = {arm: {r["gbd"][:8] for r in rows if r["arm"] == arm and
                            r["repeat"] == rep and r["status"] == "UNSAT"}
                      for arm in ("32", "33", "off")}
            self.assertEqual(len(solved["32"]), 16)
            self.assertEqual(solved["33"], solved["32"] | set(TARGETS))
            self.assertEqual(len(solved["33"]), 19)
            self.assertFalse(solved["off"])
        ids = {}
        for r in rows:
            if r["status"] == "UNSAT":
                self.assertEqual(ids.setdefault(r["gbd"], r["sha256"]), r["sha256"])
            if r["gbd"][:8] in TARGETS and r["arm"] == "off":
                self.assertEqual(r["status"], "TIMEOUT")
        self.assertEqual(sum(bool(x["grants"]) for x in rows), 15)

    def test_renaming(self):
        rows = self.data["variants"]
        self.assertEqual({(r["gbd"], r["seed"]) for r in rows},
                         set(product(self.graphs, (None, *SEEDS))))
        self.assertEqual(len(rows), 20)
        self.assertEqual(len({r["input_sha256"] for r in rows}), 20)
        for r in rows:
            g, direct, timed = r["gbd"], r["direct"], r["trial"]
            self.assertEqual((timed["gbd"], timed["arm"]), (g, "33"))
            self.assertEqual(r["input_sha256"] == self.cases[g]["sha256"], r["seed"] is None)
            if g[:8] not in TARGETS:
                self.assertIsNone(direct["ready"])
                self.assertEqual(direct["status"], 0)
                self.assertIn(timed["status"], ("TIMEOUT", "UNKNOWN"))
                continue
            k, h = TARGETS[g[:8]]
            self.assertEqual((direct["inputs"], direct["rank"], direct["columns"]), (256, k, h))
            self.assertEqual((direct["status"], direct["nodes"]), (20, 0))
            self.assertTrue(0 < direct["ready"] < .1)
            self.assertEqual(timed["path"], "prefix-hall")
            self.assertEqual(direct["sha256"], timed["sha256"])
            self.assertEqual(timed["steps"], cost(256, k, h))
            self.assertEqual(direct["proof_steps"], timed["steps"])

    def test_replay(self):
        data = self.data
        used = set()
        for row in data["trials"] + [v["trial"] for v in data["variants"]]:
            if row["status"] != "UNSAT":
                self.assertIn(row["status"], ("TIMEOUT", "UNKNOWN"))
                self.assertFalse(row["grants"])
                self.assertNotIn("sha256", row)
                continue
            self.assertEqual(self.cases[row["gbd"]]["result"], "unsat")
            self.assertGreater(row["check_seconds"], 0)
            if row["path"] == "prefix-hall":
                self.assertEqual(row["grants"], ["proof_extension"])
                self.assertLess(row["seconds"], 1.)
            replay = data["replay"][row["sha256"]]
            self.assertEqual((replay["gbd"], total(replay)), (row["gbd"], row["steps"]))
            used.add(row["sha256"])
        self.assertEqual(used, set(data["replay"]))
        self.assertEqual(len(used), 28)
        self.assertEqual(sum(map(total, data["replay"].values())), 17586829)
