"""Cross-check the locked population, pairings, decisions and diagnostic."""
from collections import Counter
import json
from pathlib import Path
import unittest

from np.benchmarks.atlas41.run import NEW, OLD, CONTROL, CHECKER, sha
from .select_cases import LABELS, rank

HERE = Path(__file__).parent


def read(name):
    return json.loads((HERE/(name+".json")).read_bytes())


class PublicTransfer(unittest.TestCase):
    def test_population(self):
        pool = read("selection")
        lock = read("inputs42")
        self.assertEqual(lock["selection"],sha(HERE/"selection.json"))
        cases = lock["instances"]
        self.assertEqual(len(cases),32)
        self.assertEqual(cases,sorted(cases,key=rank))
        self.assertEqual(Counter(x["family"] for x in cases),Counter({f:2 for f in LABELS}))
        self.assertEqual(Counter(x["result"] for x in cases),{"sat":12,"unsat":20})
        for key in ("gbd","isohash","sha256"):
            self.assertEqual(len({x[key] for x in cases}),32)
        old = [c for path in pool["excluded_locks"]
               for c in json.loads((HERE.parent/path).read_bytes())["instances"]]
        self.assertEqual(read("retired"), sorted({c["sha256"] for c in old}))
        self.assertFalse(set(read("retired")) & {c["sha256"] for c in cases})
        prior = {c.get(k) for c in old for k in ("gbd","isohash")}
        for c,selected in zip(cases,pool["instances"],strict=True):
            self.assertTrue(selected.items()<=c.items())
            self.assertFalse({c["gbd"],c["isohash"]} & prior)

    def test_pairs(self):
        data = read("results42")
        self.assertEqual([data[k] for k in ("prior","front","controller","checker")],
                         [OLD,NEW,CONTROL,CHECKER])
        self.assertEqual(data["lock"],sha(HERE/"inputs42.json"))
        rows = data["trials"]
        labels = {c["gbd"]:c["result"] for c in read("inputs42")["instances"]}
        self.assertEqual(Counter((r["gbd"],r["arm"]) for r in rows),
                         Counter((g,a) for g in labels for a in ("34","35")))
        for a,b in zip(rows[::2],rows[1::2],strict=True):
            for k in ("gbd","proof","trace_bytes","status","steps","grants"):
                self.assertEqual(a[k],b[k])
        for r in rows:
            if r["status"]=="UNSAT":
                self.assertEqual(labels[r["gbd"]],"unsat")
                self.assertGreater(r["check_seconds"],0)
                self.assertEqual(len(r["proof"]),64)
                self.assertGreater(r["steps"],0)
            else:
                self.assertIsNone(r["proof"])
        self.assertEqual(Counter(x["status"] for x in rows),{"UNSAT":22,"UNKNOWN":26,"TIMEOUT":16})
        late = {(x["gbd"],x["arm"]) for x in rows if x["grants"] and not x["proof"]}
        diag = read("diagnostic42")
        self.assertEqual({(d["gbd"],d["arm"]) for d in diag},late)
        self.assertEqual(len(diag),2)
        self.assertEqual(diag[0]["proof"],diag[1]["proof"])
        for d in diag:
            self.assertEqual((d["path"],d["steps"]),("graph",9740740))
            self.assertGreater(d["check_seconds"],0)
