"""Consistency and corruption checks for the public evidence."""
from itertools import product
import json
from pathlib import Path
import unittest

from .probe import KEYS, verify
from .regression import CONTROL, CHECKER, NEW, OLD

HERE = Path(__file__).parent
TARGETS = {"46d75199": (64,63,91,658,103666,1244540),
           "a6ed647f": (55,54,155,950,201886,974742)}


def read(name):
    return json.loads((HERE / name).read_bytes())


def check_archive(test, data, cases):
    test.assertEqual((data["prior"], data["front"], data["controller"], data["checker"]),
                     (OLD, NEW, CONTROL, CHECKER))
    digests = set()
    traces = {}
    for trial in data["trials"] + [v["trial"] for v in data.get("variants", [])]:
        if trial["status"] != "UNSAT":
            test.assertIn(trial["status"], ("TIMEOUT", "UNKNOWN"))
            test.assertFalse(trial["grants"])
            test.assertNotIn("sha256", trial)
            continue
        key = trial["gbd"]
        test.assertEqual(cases[key]["result"], "unsat")
        digest = trial["sha256"]
        digests.add(digest)
        trace = data["replay"][digest]
        test.assertEqual(trace["gbd"], key)
        test.assertGreater(trial["check_seconds"], 0)
        test.assertEqual(sum(trace[k] for k in ("pure","rat","rup")),trial["steps"])
    for t in data["trials"]:
        if t["status"] == "UNSAT":
            test.assertEqual(traces.setdefault(t["gbd"], t["sha256"]), t["sha256"])
    test.assertEqual(digests,set(data["replay"]))


class Branching(unittest.TestCase):
    def test_refuse_bad_trees(self):
        # A star with the center chosen, then with both leaves available.
        a = {1:{2,3}, 2:{1}, 3:{1}}
        ok = dict(vertices=[1,2,3], lower=[2,3], slots=2, preorder=[1, [], [[2],[3]]])
        self.assertEqual(verify(a,[ok]), dict(lower=2, upper=2, leaves=2, depth=1))
        for bad in (dict(lower=[1,2]), dict(slots=1), dict(vertices=[1,2]),
                    dict(preorder=[1, [], [[2,3]]]), dict(preorder=[1, [], [[2]]]),
                    dict(preorder=[1, [[3]], [[2],[3]]]), dict(preorder=[1, []]),
                    dict(preorder=[1, [], [[2],[3]], []])):
            with self.assertRaises(ValueError):
                verify(a, [ok | bad])

    def test_tree_counts(self):
        rows = read("probe.json")
        self.assertEqual(len(rows),10)
        for t in rows:
            self.assertEqual(t["cert_leaves"], sum(c["leaves"] for c in t["components"]))
            self.assertEqual(t["cert_upper"], sum(c["upper"] for c in t["components"]))
            self.assertEqual(t["cert_lower"], sum(c["lower"] for c in t["components"]))
            self.assertEqual(t["closed"], t["cert_upper"]<t["k"])
            key = t["gbd"][:8]
            if t["split"]:
                self.assertEqual(t["cert_lower"], t["cert_upper"])
                self.assertEqual(t["cert_upper"], 63 if key==KEYS[0] else 50)
                self.assertEqual(t["cert_leaves"], {KEYS[0]:(110,91),KEYS[1]:(1335,1168)}
                                 [key][t["clique"]])
            elif t["closed"]:
                self.assertEqual((key,t["clique"],t["cert_leaves"]), (KEYS[0],True,14742))
            else:
                self.assertEqual((t["visited"],t["capped"]), (100000,1))
        lower = read("lower.json")
        self.assertEqual(set(lower), set(KEYS))
        for key,row in lower.items():
            self.assertEqual(sum(row["blocked"].values()), row["n"])
            self.assertEqual(row["min_depth"], max(2,row["root"]-row["k"]+1))
            self.assertEqual(row["min_leaves"], row["min_depth"]+1)

    def test_trials(self):
        cases = {c["gbd"]: c for p in ("../atlas35/inputs1.json","../atlas38/inputs.json")
                 for c in read(p)["instances"] if c["family"]=="independent-set"}
        data = read("regression.json")
        check_archive(self,data,cases)
        self.assertEqual(len(data["replay"]),9)
        rows = data["trials"]
        ids = set(product(cases,("33","34"),range(3)))
        ids.update(product([g for g in cases if g[:8] in KEYS],("off",),range(3)))
        self.assertEqual(len(rows),63)
        self.assertEqual({(t["gbd"],t["arm"],t["repeat"]) for t in rows},ids)
        for rep in range(3):
            solved = {arm:{t["gbd"][:8] for t in rows if t["repeat"]==rep and
                      t["arm"]==arm and t["status"]=="UNSAT"} for arm in ("33","34","off")}
            self.assertEqual(solved["33"], {"4a8285a5","6c52aca5","dd5fc8da"})
            self.assertEqual(solved["34"], solved["33"] | set(TARGETS))
            self.assertFalse(solved["off"])
        for t in rows:
            if t["gbd"][:8] in TARGETS and t["arm"]=="34":
                self.assertEqual((t["path"], t["grants"]), ("branch-hall", ["proof_extension"]))
        self.assertEqual(len({t["input_sha256"] for t in data["variants"]}),7)
        for t in data["variants"]:
            key, d = t["gbd"][:8], t["direct"]
            if key not in TARGETS:
                self.assertEqual((key,d["code"],d["ready"]),("a917b02a",0,None))
                continue
            self.assertEqual(d["sha256"],t["trial"]["sha256"])
            self.assertTrue(0 < d["ready"] < .1)
            self.assertEqual(tuple(d[k] for k in ("rank","columns","rank_leaves","rank_roles",
                                                  "join_steps","proof_steps")), TARGETS[key])
