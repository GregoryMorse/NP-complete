"""Audit the archived run without any private paths or native executables."""
from collections import Counter
import json
import unittest

from np.native_sat.build import sha
from np.tests.test_native_adaptive import counts
from . import panel, report, run

HERE = panel.HERE
NAME = "relativized-pigeon-hole"


def read(name):
    return json.loads((HERE/name).read_bytes())


class Evidence(unittest.TestCase):
    def test_population(self):
        manifest = read("selection.json")
        self.assertEqual((manifest["previous"],manifest["current"]),(panel.SNAPSHOT,panel.CURRENT))
        rows = manifest["instances"]
        self.assertEqual(Counter(r["result"] for r in rows),{"sat":20,"unsat":24})
        self.assertEqual(rows,sorted(rows,key=lambda x:panel.rank(x["gbd"])))
        for key in ("gbd","isohash","family"):
            self.assertEqual(len({r[key] for r in rows}),44)
        self.assertTrue(panel.EXCLUDE.isdisjoint(r["family"] for r in rows))
        snapshot = read("freeze.json")
        self.assertEqual(snapshot["sources"]["np/benchmarks/atlas08/selection.json"],sha(HERE/"selection.json"))
        for path in ("panel.py","run.py"):
            self.assertEqual(snapshot["sources"]["np/benchmarks/atlas08/"+path],sha(HERE/path))
        self.assertEqual((snapshot["engines"],snapshot["solver_seed"],snapshot["order_seed"]),
                         (list(run.ENGINES),0,run.SEED))
        self.assertEqual((snapshot["cap_bytes"],snapshot["seconds"],snapshot["check_seconds"]),
                         (12_000_000_000,60,300))
        self.assertEqual(len(snapshot["binaries"]),7)

    def test_jobs(self):
        for i in (0,1):
            m = read(f"inputs{i}.json")
            self.assertEqual(m["selection"],sha(HERE/"selection.json"))
            cases = panel.cases(i)
            for x,y in zip(cases,m["instances"],strict=True):
                self.assertEqual(x,{k:y[k] for k in x})
                for k in ("sha256","xz_sha256"):
                    self.assertRegex(y[k],r"^[0-9a-f]{64}$")
                self.assertGreater(y["bytes"],0)
            data = read(f"results{i}.json")
            env, rows = data["environment"],data["records"]
            self.assertEqual(env["freeze"],sha(HERE/"freeze.json"))
            self.assertEqual(env["inputs"],sha(HERE/f"inputs{i}.json"))
            self.assertEqual((env["shard"],len(set(env["cpus"]))),(i,run.WORKERS))
            self.assertEqual([(r["gbd"],r["engine"]) for r in rows],run.schedule(i))
            self.assertEqual(len(rows),88)
            by_id = {c["gbd"]:c for c in cases}
            for r in rows:
                c = by_id[r["gbd"]]
                self.assertEqual(r["family"],c["family"])
                self.assertIn(r["cpu"],env["cpus"])
                self.assertGreater(r["peak"],0)
                self.assertLessEqual(r["peak"],run.CAP+4096)
                self.assertLess(r["start"],r["end"])
                self.assertEqual(r["mode"],"auto" if r["engine"]=="atlas" else "stock")
                if report.solved(r):
                    self.assertFalse(r["oom"])
                    self.assertEqual(r["status"].lower(),c["result"])
                    self.assertLessEqual(r["seconds"],run.TIME)
                    self.assertLessEqual(r["check_s"],run.CHECK)
                    self.assertRegex(r["sha256"],r"^[0-9a-f]{64}$")
                    self.assertEqual(r["certificate"],"model" if c["result"]=="sat" else
                                     "LRAT" if r["engine"] in ("cadical","atlas") else "DRAT")
                    self.assertEqual(r["seconds"],r["par2"])
                else:
                    self.assertIn(r["status"],("TIMEOUT","OOM","CHECK_TIMEOUT"))
                    self.assertEqual(r["par2"],2*run.TIME)
        self.assertEqual(report.render(),(HERE/"RESULTS.md").read_text(encoding="utf-8"))

    def test_retired(self):
        scanned = read("final-census.json")
        self.assertEqual(len(scanned),20)
        verified = {r["family"]:r for r in scanned if "k" in r}
        self.assertEqual(set(verified),{"pigeon-hole","fpga-routing",NAME})
        for r in verified.values():
            k,rsize,w,p = (r[key] for key in ("k","r","width","passes"))
            self.assertEqual((r["additions"],r["variables"]-r["n"]),counts(k,rsize,w,p,r["touched"]))
            self.assertEqual(r["clauses"]-r["m"],(k-1)*(3*w-2))
            self.assertLessEqual(r["touched"],120000)
            self.assertLessEqual(r["additions"],450000)
        v = verified[NAME]
        self.assertEqual((v["width"],v["passes"],v["moves"],v["additions"]),(1,6,279,262411))
        self.assertGreater(v["touched"]+(50-6-1)*425,120000)
        rows = read("final-retired.json")
        self.assertEqual(len(rows),38)
        auto = [r for r in rows if r["family"]==NAME and r["mode"]=="auto"]
        self.assertEqual([r["seed"] for r in auto],[0,1,2])
        self.assertEqual(len({r["sha256"] for r in auto}),1)
        for r in auto:
            self.assertEqual((r["status"],r["certificate"],r["backend"]),("UNSAT","LRAT","cadical"))
            self.assertEqual(r["proof_bytes"]-v["prefix_bytes"],(HERE/(NAME+".suffix.lrat")).stat().st_size)

    def test_scored_hits_and_relabel_control(self):
        rows = report.records()
        self.assertEqual(Counter(r["engine"] for r in rows if report.solved(r)),
                         dict(atlas=8,cadical=5,kissat=9,ae=10))
        hits = {r["family"]:r for r in rows if r["engine"]=="atlas" and
                r["stage"] in ("applied","front")}
        self.assertEqual(set(hits),{"lights-out","sudoku-php","register-allocation","clique-formulas"})
        self.assertTrue(all(report.solved(r) for r in hits.values()))
        clique = hits["clique-formulas"]
        self.assertEqual((clique["k"],clique["r"],clique["passes"],clique["width"]),(10,45,2,45))
        self.assertEqual(counts(10,45,45,2,clique["touched"])[0],clique["additions"])
        controls = read("control.json")
        self.assertEqual(len(controls),6)
        for ordered in (True,False):
            group = [r for r in controls if r["ordered"]==ordered]
            self.assertEqual([r["seed"] for r in group],[0,1,2])
            self.assertEqual(len({r["cnf"] for r in group}),1)
            self.assertEqual({r["status"] for r in group},{"UNSAT" if ordered else "TIMEOUT"})
        self.assertEqual(controls[0]["sha256"],clique["sha256"])
