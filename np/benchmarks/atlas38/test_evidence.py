"""Check the frozen split, repeated outcomes and integer arithmetic offline."""
from itertools import product
import json
from pathlib import Path
import unittest

from .run import BASELINE, CHECKER, CONTROLLER, FRONT, SELECTION, sha

HERE = Path(__file__).parent


def read(name):
    return json.loads((HERE / name).read_bytes())


class Focus(unittest.TestCase):
    def test_population(self):
        old = read("../atlas35/selection.json")
        new = read("selection.json")
        self.assertEqual(new["sources"], old["sources"])
        lock = read("inputs.json")
        self.assertEqual(lock["selection"], sha(SELECTION))
        self.assertEqual(len(lock["instances"]), 4)
        retired = {r[k] for r in old["instances"] for k in ("gbd", "isohash")}
        seen = set()
        for case, row in zip(new["instances"], lock["instances"], strict=True):
            self.assertEqual(case, {k: row[k] for k in case})
            self.assertEqual(row["family"], "independent-set")
            ids = {row["gbd"], row["isohash"]}
            self.assertFalse((retired | seen) & ids)
            seen.update(ids)
        self.assertEqual(sum(r["result"] == "sat" for r in new["instances"]), 2)
        self.assertEqual(old["remaining"]["independent-set"], 4+sum(
            r["family"] == "independent-set" and r["stratum"] == "focus"
            for r in old["instances"]))

    def test_scoring(self):
        d = read("fresh.json")
        reference = read("../atlas37/results.json")
        for key, digest in (("front", FRONT), ("prior", BASELINE),
                            ("controller", CONTROLLER), ("checker", CHECKER)):
            self.assertEqual(d[key], digest)
            self.assertEqual(reference[key], digest)
        self.assertEqual(d["manifest"], sha(HERE / "inputs.json"))
        cases = {r["gbd"]: r for r in read("inputs.json")["instances"]}
        self.assertEqual(len(d["trials"]), 36)
        self.assertEqual({(r["gbd"], r["arm"], r["repeat"]) for r in d["trials"]},
                         set(product(cases, ("32", "33", "off"), range(3))))
        for r in d["trials"]:
            self.assertEqual(r["status"], "TIMEOUT" if cases[r["gbd"]]["result"] == "sat"
                             else "UNKNOWN")
            self.assertFalse(r["grants"])
        self.assertEqual(d["replay"], {})

    def test_bounds_and_graph_overlap(self):
        fresh = {r["gbd"]: r for r in read("inputs.json")["instances"]}
        retired = {r["gbd"] for r in read("../atlas35/inputs1.json")["instances"]
                   if r["family"] == "independent-set"}
        groups = list(read("graphs.json").values())
        self.assertEqual(sorted(sum(groups, [])), sorted(retired | fresh.keys()))
        self.assertEqual(len(groups), 4)
        self.assertTrue(all(retired.intersection(ids) for ids in groups))
        bounds = read("bounds.json")
        self.assertEqual(bounds.keys(), fresh.keys())
        for g, row in bounds.items():
            self.assertEqual(row["sha256"], fresh[g]["sha256"])
            w = row["witness"]["weights"]
            self.assertEqual(len(w), row["n"])
            self.assertTrue(all(type(v) is int and v >= 0 for v in w))
            self.assertEqual(sum(w), row["weight"])
            cap = row["max_clique_weight"]
            self.assertGreater(cap, 0)
            self.assertEqual((sum(w)+cap-1)//cap, row["necessary"])
            self.assertGreaterEqual(row["necessary"], row["k"])
            self.assertEqual(row["necessary"], {60: 69, 61: 69, 55: 58, 64: 64}[row["k"]])
