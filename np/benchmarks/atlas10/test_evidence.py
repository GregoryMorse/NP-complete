"""Audit the archived rows and timing rules without running a solver."""
from collections import Counter
import unittest

from np.native_sat.build import sha
from . import cover, panel, report, run
from .report import read, solved
from .retired import FAMILIES

HERE = panel.HERE


class Evidence(unittest.TestCase):
    def test_population(self):
        manifest = read("selection.json")
        self.assertEqual((manifest["previous"],manifest["current"]),(panel.old.SNAPSHOT,panel.old.CURRENT))
        self.assertEqual(manifest["retired"],sha(panel.old.HERE/"selection.json"))
        cases = manifest["instances"]
        self.assertEqual(Counter(x["result"] for x in cases),{"sat":40,"unsat":40})
        self.assertEqual(Counter(Counter(x["family"] for x in cases).values()),{1:46,2:17})
        self.assertEqual(cases,sorted(cases,key=lambda x:panel.rank(x["gbd"])))
        self.assertTrue(panel.EXCLUDE.isdisjoint(x["family"] for x in cases))
        previous = panel.old.cases(0)+panel.old.cases(1)
        for tag in ("gbd","isohash"):
            seen = {x[tag] for x in cases}
            self.assertEqual(len(seen),80)
            self.assertTrue(seen.isdisjoint(x[tag] for x in previous))

    def test_freeze(self):
        self.assertEqual(sha(HERE/"freeze.json"),"658fd59f054fdf38641725d63321089bcd7da50512b2f081472a48cec53e0496")
        f = read("freeze.json")
        self.assertEqual((f["seconds"],f["cap_bytes"],f["check_seconds"],f["workers"]),
                         (60,12_000_000_000,300,10))
        self.assertEqual((f["solver_seed"],f["order_seed"]),(0,run.SEED))
        self.assertEqual(f["variants"],{k:list(v) for k,v in run.CONFIGS.items()})
        self.assertEqual(len(f["binaries"]),7)
        for path in ("selection.json","panel.py","run.py"):
            self.assertEqual(f["sources"]["np/benchmarks/atlas10/"+path],sha(HERE/path))
        previous = panel.old.HERE.parent/"atlas09"/"comparison-freeze.json"
        import json
        refs = json.loads(previous.read_bytes())["binaries"]
        for name in ("kissat-solver","ae-solver","lrat-check","drat-trim","cadical"):
            self.assertEqual(refs[name],f["binaries"][name])

    def test_retired(self):
        rows = read("retired.json")
        self.assertEqual({x["input"]["family"] for x in rows},FAMILIES)
        self.assertEqual(sum(solved(x["score"]) for x in rows),6)
        for x in rows:
            c,r = x["input"],x["score"]
            if solved(r):
                self.assertEqual(c["result"],r["status"].lower())
                self.assertEqual(r["certificate"],"LRAT" if c["result"]=="unsat" else "model")
        proof = read("cover.json")
        self.assertEqual(proof["sha256"],next(x["score"]["sha256"] for x in rows if x["score"]["path"]=="cover"))
        self.assertTrue(proof["exact_multiset"])
        self.assertEqual((proof["n"],proof["m"]),(18718,111923))
        self.assertEqual((proof["additions"],proof["fresh"]),(cover.cost(7,7),344))
        self.assertNotIn("2",proof["input_hint_widths"])
        sliced = proof["offline_slice"]
        self.assertEqual((sliced["additions"],sliced["max_width"]),(7864,9))
        for k in range(3,14):
            for d in range(1,20):
                expected = 3*k**2+8*k+6+(d-1)*(3*k**3+8*k**2+2*k+3)
                self.assertEqual(cover.cost(k,d),expected)

    def test_matrix(self):
        inputs = set()
        for i in (0,1):
            lock = read(f"inputs{i}.json")
            self.assertEqual(lock["selection"],sha(HERE/"selection.json"))
            for a,b in zip(panel.cases(i),lock["instances"],strict=True):
                self.assertEqual(a,{k:b[k] for k in a})
                for k in ("sha256","xz_sha256"):
                    self.assertRegex(b[k],r"^[0-9a-f]{64}$")
                inputs.add(b["sha256"])
            archive = read(f"results10-{i}.json")
            env = archive["environment"]
            self.assertEqual((env["shard"],env["order_seed"]),(i,run.SEED))
            self.assertEqual(env["inputs"],sha(HERE/f"inputs{i}.json"))
            self.assertEqual(env["runner"],sha(HERE/"run.py"))
            self.assertEqual(env["freeze"],sha(HERE/"freeze.json"))
            self.assertEqual(len(set(env["cpus"])),10)
            scheduled = run.order(lock["instances"])
            self.assertEqual(len(scheduled),240)
            for (case,e),r in zip(scheduled,archive["records"],strict=True):
                self.assertEqual((r["gbd"],r["family"],r["engine"]),(case["gbd"],case["family"],e))
                self.assertIn(r["cpu"],env["cpus"])
                self.assertGreater(r["peak"],0)
                if solved(r):
                    self.assertEqual(r["status"].lower(),case["result"])
                    self.assertEqual(r["oom"],0)
                    self.assertEqual(r["par2"],r["seconds"])
                    self.assertLessEqual(r["seconds"],60)
                    self.assertLessEqual(r["check_s"],300)
                    self.assertRegex(r["sha256"],r"^[0-9a-f]{64}$")
                    fmt = "DRAT" if e in ("ae","kissat","atlas-ae") and r["stage"] not in ("applied","front") else "LRAT"
                    self.assertEqual(r["certificate"],"model" if r["status"]=="SAT" else fmt)
                else:
                    self.assertEqual(r["par2"],120)
                if r.get("stage")=="applied":
                    self.assertEqual(r["backend"],"cadical")
                    self.assertIn(e,report.ARMS)
        self.assertEqual(len(inputs),80)

    def test_outcomes(self):
        rows = report.records()
        self.assertEqual(len({r["gbd"] for r in rows if solved(r)}),31)
        self.assertEqual(Counter(r["status"] for r in rows),
                         {"SAT":76,"UNSAT":50,"TIMEOUT":351,"CHECK_TIMEOUT":3})
        self.assertEqual(sum(r["oom"] for r in rows),0)
        for e,n,t in zip(report.ENGINES,(17,17,20,24,21,27),
                         (7810.15,7799.78,7620.83,7029.14,7399.66,6890.62),strict=True):
            current = [r for r in rows if r["engine"]==e]
            self.assertEqual(sum(map(solved,current)),n)
            self.assertEqual(round(sum(x["par2"] for x in current),2),t)
        for a,b,n in (("atlas","cadical",6),("atlas-ae","ae",5)):
            wins,losses,*_ = report.comparison(rows,a,b)
            self.assertEqual((len(wins),len(losses)),(7,0))
            self.assertEqual(sum(report.describe(x)!="fallback" for x in wins),n)

    def test_previous_release(self):
        rows = report.records()
        current = {r["gbd"]:r for r in rows if r["engine"]=="atlas" and solved(r)
                   and report.describe(r)!="fallback"}
        self.assertEqual(Counter(report.describe(r) for r in current.values()),
                         {"hall":2,"field3":2,"factored":1,"block":1})
        previous = [read(f"previous{i}.json") for i in (0,1)]
        self.assertEqual(previous[0]["binaries"],previous[1]["binaries"])
        frozen = read("freeze.json")["binaries"]
        self.assertEqual(previous[0]["binaries"]["cadical"],frozen["cadical"])
        self.assertEqual(previous[0]["binaries"]["checker"],frozen["lrat-check"])
        for shard in previous:
            self.assertEqual(shard["revision"],"31d436e")
            for x in shard["records"]:
                new = current.pop(x["gbd"])
                old = x["result"]
                for key in ("status","path","stage","certificate"):
                    self.assertEqual(old[key],new[key])
                if old["status"]=="UNSAT":
                    self.assertEqual(old["sha256"],new["sha256"])
        self.assertFalse(current)

    def test_report(self):
        self.assertEqual((HERE/"RESULTS.md").read_text(encoding="utf-8"),report.render())
