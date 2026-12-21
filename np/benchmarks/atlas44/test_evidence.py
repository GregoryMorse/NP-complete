"""Offline consistency checks for the retrospective measurements."""
from collections import Counter
import hashlib
from itertools import product
import unittest

from np.benchmarks.atlas43.report import read as previous
from .inputs import cases, VERIFY, SWINGS, PHP
from .original import Original
from .report import ROOT, common_seeds, read, render, summary, trials


def sha(path):
    return hashlib.sha256((ROOT/path).read_bytes()).hexdigest()


class Evidence(unittest.TestCase):
    def test_receipts(self):
        receipts = read("receipts")["sha256"]
        self.assertEqual(len(receipts),7)
        for file,digest in receipts.items():
            self.assertEqual(sha(file),digest,file)
        self.assertEqual(sha("census.cpp"),read("study")["source"])
        self.assertEqual(sha("original.py"),read("original")["runner"])
        self.assertEqual(sha("study.json"),read("original")["study"])
        self.assertEqual(render().encode(),(ROOT/"RESULTS.md").read_bytes())

    def test_census(self):
        records = read("study")["records"]
        self.assertCountEqual([r["index"] for r in records],VERIFY)
        for r in records:
            c = cases[r["index"]]
            self.assertEqual((r["gbd"],r["family"],r["solved"]),(c["gbd"],c["family"],c["any"]))
            outputs = r["active"]-r["free"]
            self.assertEqual(outputs,sum(r[k] for k in ("and","mux","maj","xor")))
            self.assertLessEqual(r["free"]+outputs+r["fixed"],c["n"])
            self.assertLessEqual(r["sim512"]["constants"],r["sim256"]["constants"])
            self.assertGreaterEqual(r["sim512"]["classes"],r["sim256"]["classes"])
            self.assertEqual(r["sim_models"],0)
            for k in ("2","3"):
                self.assertLessEqual(r["paired"+k],r["xor"+k])
                self.assertLessEqual(r["paired"+k],r["pairs"+k])
                self.assertLessEqual(r["supports"+k],r["pairs"+k])
            for s in (r["sim256"],r["sim512"]):
                h = {int(k):v for k,v in s["sizes"].items()}
                self.assertTrue(all(k>=2 and v>=1 for k,v in h.items()))
                self.assertEqual(max(h,default=0),s["largest"])
                self.assertEqual(sum(h.values())+s["singletons"],s["classes"])
                self.assertEqual(sum(k*v for k,v in h.items()),s["repeated_wires"])
                self.assertEqual(s["repeated_wires"]+s["singletons"]+s["constants"],outputs)
                self.assertLessEqual(s["balanced_beyond"],s["beyond_structure"])
                self.assertLessEqual(s["beyond_structure"],outputs-s["constants"]-s["classes"])

    def test_probes(self):
        selected = {r["gbd"]:r for r in read("study")["records"]}
        local = Counter()
        for r in selected.values():
            s = r["sim512"]
            counts = Counter(t["balanced"] for t in r["probes"])
            self.assertEqual(counts[True],min(64,s["balanced_beyond"]))
            self.assertEqual(counts[False],min(64,s["beyond_structure"]-s["balanced_beyond"]))
            for t in r["probes"]:
                self.assertRegex(t["cnf"],"^[a-f0-9]{64}$")
                self.assertNotEqual(t["a"],abs(t["b"]))
                self.assertEqual("lrat" in t,t["result"]=="identity")
                local[t["result"]] += 1
        self.assertEqual(local,{"identity":165,"difference":870})
        original = read("original")["records"]
        self.assertCountEqual([r["gbd"] for r in original],
                              [g for g,r in selected.items() if r["probes"] and cases[r["index"]]["m"]<=3_000_000])
        raw = Counter()
        for r in original:
            for pair,t in zip(r["hints"],selected[r["gbd"]]["probes"],strict=True):
                self.assertEqual(len(pair),2)
                self.assertGreaterEqual(min(pair),0)
                raw[sum(bool(x) for x in pair),t["result"]] += 1
        self.assertEqual(sum(raw.values()),779)
        self.assertEqual((raw[2,"identity"],raw[2,"difference"]),(114,49))

    def test_rup_directions(self):
        db = Original([(1,),(-1,-2,3),(-3,4),(-4,-5)])
        self.assertTrue(db.proof((-2,-5)))
        self.assertFalse(db.proof((2,5)))
        self.assertFalse(db.proof((2,-5)))
        self.assertTrue(db.proof((-2,-5)))

    def test_backend(self):
        other = [i for i,c in enumerate(cases) if c["result"]=="sat" and i not in SWINGS]
        self.assertEqual(len(other),35)
        for kind,ids,seeds in (("phase",SWINGS,range(3)),("control",other,range(2))):
            arms = read(kind+"0")["arms"]
            data = trials(kind)
            self.assertCountEqual([(t["index"],t["seed"],t["arm"]) for t in data],product(ids,seeds,arms))
            for shard in (0,1):
                lock = read(kind+str(shard))
                self.assertEqual(lock["shard"],shard)
                self.assertEqual(lock["arms"],arms)
                self.assertEqual(lock["binary"],previous("freeze")["binaries"]["solver"])
                self.assertEqual((lock["cap"],lock["seconds"]),(4_000_000_000,60))
                self.assertEqual(lock["runner"],sha("phases.py" if kind=="phase" else "control.py"))
                if kind=="control":
                    self.assertEqual(lock["worker"],sha("phases.py"))
                cpus = {}
                for t in lock["trials"]:
                    i,s = t["index"],t["seed"]
                    self.assertEqual((ids.index(i)+(s if kind=="phase" else 0))%2,shard)
                    self.assertEqual(t["gbd"],cases[i]["gbd"])
                    self.assertEqual(cpus.setdefault((i,s),t["cpu"]),t["cpu"])
                    self.assertEqual(t["checked"]=="model",t["status"]=="SAT")
                    self.assertIn(t["status"],("SAT","TIMEOUT","OOM"))
                    if t["status"]=="SAT":
                        self.assertTrue(0<t["seconds"]<=60)
        self.assertEqual([x[1] for x in summary("phase")],[23,19,27,8,23,8,25])
        self.assertEqual(list(summary("phase"))[2][2:4],[9,5])
        self.assertEqual([x[1:4] for x in summary("control")],[[17,0,0],[21,4,0]])

        self.assertEqual(list(common_seeds())[-1][2:7],[100,39,11,5,22])

    def test_php(self):
        h = read("hall")
        self.assertEqual(h["gbd"],cases[PHP]["gbd"])
        self.assertEqual(len(h["trials"]),3)
        self.assertEqual(len({t["proof_sha256"] for t in h["trials"]}),1)
        for t in h["trials"]:
            stats = t["stages"][0]["stats"]
            self.assertEqual((t["status"],t["certificate"],stats["path"]),("UNSAT","LRAT","restored-hall"))
            self.assertEqual((stats["hall"],stats["restored"],stats["proof_steps"]),(12,12,6196))
            self.assertEqual(sum(t["strict"][k] for k in ("rup","rat","pure")),6196)
            self.assertEqual(t["strict"]["retained"],cases[PHP]["m"])
