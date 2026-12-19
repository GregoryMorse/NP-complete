"""Cross-check retired identity, resources, proof equivalence and observer controls."""
from collections import Counter
import json
from pathlib import Path
import unittest

from np.benchmarks.atlas13.long_report import archive

HERE = Path(__file__).parent


def read(name):
    return json.loads((HERE/f"{name}.json").read_bytes())


class LiveArchive(unittest.TestCase):
    def test_binary_bytes_and_results(self):
        old = read("diagnostics")
        new = read("binary")
        self.assertEqual(new["binaries"],old["binaries"])
        text = {(r["key"],r["mode"]):r for r in old["trials"] if r["action"]=="solve"}
        self.assertEqual(len(new["trials"]),15)
        self.assertEqual(len(new["proofs"]),5)
        for r in new["trials"]:
            self.assertLessEqual(r["peak"],12_000_000_000)
            if r["action"]=="solve" and r["status"]=="UNSAT_REPORTED":
                p=new["proofs"][r["key"]+"-"+r["mode"]]
                self.assertEqual(p["bytes"],r["bytes"])
                original=text[r["key"],r["mode"].split("-bin")[0]]
                self.assertEqual((p["decoded_bytes"],p["decoded_sha256"]),
                                 (original["bytes"],original["sha256"]))
                self.assertLess(p["bytes"],p["decoded_bytes"]/2)
        checks=Counter(r["status"] for r in new["trials"] if r["action"]!="solve")
        self.assertEqual(checks,{"VERIFIED":1,"TIMEOUT":4,"OOM":3})
        self.assertEqual(next(r for r in new["trials"] if r["status"]=="VERIFIED")["mode"],
                         "cadical-lrat-bin")

    def test_cache_control(self):
        data=read("binary")
        p=data["proofs"]
        name="5a72cb58-ae-bin"
        self.assertEqual(p[name]["binary_sha256"],p[name+"-drop"]["binary_sha256"])
        solvers={t["mode"]:t for t in data["trials"] if t["key"]=="5a72cb58" and t["action"]=="solve"}
        for k in ("ae-bin","cadical-lrat-bin"):
            a,b=solvers[k],solvers[k+"-drop"]
            self.assertGreater(b["advised"],0)
            self.assertLessEqual(b["advised"],b["bytes"])
            self.assertLess(max(v[2] for v in b["samples"]),max(v[2] for v in a["samples"]))
            self.assertEqual(a["status"], b["status"])

    def test_fixture_controls(self):
        cases=read("fixtures")["cases"]
        self.assertEqual(len(cases),7)
        for x in cases:
            arms=x["arms"]
            self.assertEqual(set(arms),{"active","observer","plain"})
            self.assertTrue(all(a["status"]=="VERIFIED" for a in arms.values()))
            for ctrl in ("observer","plain"):
                self.assertFalse(arms[ctrl]["hooks"])
            hooks=arms["active"]["hooks"]
            self.assertIn("c hook "+x["kind"],hooks[0])
            self.assertEqual(arms["active"]["conflicts"],x["first"])
            if x["case"]=="two-branches":
                self.assertIn("depth 1",hooks[0])
                self.assertIn("depth 0 units 1",hooks[1])
            else:
                self.assertIn("binaries 1" if x["case"]=="learnt-binary" else "units 1",hooks[0])

    def test_conflict_panel(self):
        d=read("live")
        by={(r["key"],r["mode"]):r for r in d["cases"]}
        old=archive()
        keys={k for k,m in by}
        self.assertEqual((len(by),len(keys),len(d["cases"])),(48,8,48))
        counts=Counter(r["status"] for r in by.values())
        self.assertEqual(counts, {"TIMEOUT":7,"UNKNOWN":41})
        for k in keys:
            self.assertEqual([r["status"] for (g,_),r in old.items() if g.startswith(k)],["TIMEOUT"]*7)
            self.assertEqual(len({by[k,m]["cpu"] for m in d["modes"]}),1)
            for mode,ctrl in [("root","observe0"),("guarded","observe4"),("guarded100","observe4")]:
                r=by[k,mode]
                if r["status"]=="UNKNOWN":
                    self.assertGreaterEqual(r["conflicts"],d["budget"])
                    self.assertEqual(r["hits"],0)
                    for key in ("decisions","conflicts","probes"):
                        self.assertEqual(r[key],by[k,ctrl][key])
        for mode,probes,expired in [("root",21,15),("guarded",105,65),("guarded100",90,0)]:
            for field,total in (("probes",probes),("expired",expired)):
                self.assertEqual(sum(r.get(field,0) for (k,m),r in by.items() if m==mode),total)
