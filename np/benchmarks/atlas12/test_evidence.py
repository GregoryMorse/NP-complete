"""Audit the archived rows and timing rules without running a solver."""
from collections import Counter
import unittest

from np.native_sat.build import sha
from . import panel, report, run
from .report import read, solved
from itertools import combinations
from math import comb
from .retired import PREFIXES

HERE = panel.HERE


class Evidence(unittest.TestCase):
    def test_population(self):
        manifest = read("selection.json")
        self.assertEqual((manifest["previous"],manifest["current"]),(panel.old.SNAPSHOT,panel.old.CURRENT))
        self.assertEqual(manifest["retired"],sha(panel.old.HERE/"selection.json"))
        self.assertEqual(manifest["retired10"],sha(panel.previous_panel.previous_panel.HERE/"selection.json"))
        self.assertEqual(manifest['retired11'],sha(panel.previous_panel.HERE/'selection.json'))
        cases = manifest["instances"]
        self.assertEqual(Counter(x["result"] for x in cases),{"sat":10,"unsat":10})
        self.assertEqual(Counter(Counter(x["family"] for x in cases).values()),{1:2,2:9})
        self.assertEqual(cases,sorted(cases,key=lambda x:panel.rank(x["gbd"])))
        self.assertTrue(panel.EXCLUDE.isdisjoint(x["family"] for x in cases))
        previous = [x for p in (panel.old,panel.previous_panel.previous_panel,panel.previous_panel)
                    for i in [0,1] for x in p.cases(i)]
        self.assertLessEqual({x["family"] for x in cases},{x["family"] for x in previous})
        for tag in ("gbd","isohash"):
            seen = {x[tag] for x in cases}
            self.assertEqual(len(seen),20)
            self.assertTrue(seen.isdisjoint(x[tag] for x in previous))

    def test_freeze(self):
        self.assertEqual(sha(HERE/"freeze.json"),"418912eff0ee962082279ce1fe476b5812b2716a970b46d04e79d30c4409cfb6")
        f = read("freeze.json")
        self.assertEqual((f["seconds"],f["cap_bytes"],f["check_seconds"],f["workers"]),
                         (60,12_000_000_000,300,10))
        self.assertEqual((f["solver_seed"],f["order_seed"]),(0,run.SEED))
        self.assertEqual(f["variants"],{k:list(v) for k,v in run.CONFIGS.items()})
        self.assertEqual(len(f["binaries"]),7)
        for path in ("selection.json","panel.py","run.py"):
            self.assertEqual(f["sources"]["np/benchmarks/atlas12/"+path],sha(HERE/path))
        previous = panel.old.HERE.parent/"atlas11"/"freeze.json"
        import json
        refs = json.loads(previous.read_bytes())["binaries"]
        self.assertEqual(f["previous"]["atlas-front"],refs["atlas-front"])
        self.assertEqual(f["previous"]["atlas-rewrite"],refs["atlas-rewrite"])
        self.assertEqual(f["previous"]["run.py"],json.loads(previous.read_bytes())["sources"]["np/native_sat/rewrite/run.py"])

    def test_retired(self):
        rows=read("retired12.json")
        self.assertCountEqual([r["gbd"][:8] for r in rows],PREFIXES)
        self.assertTrue(PREFIXES.isdisjoint(x["gbd"][:8] for x in read("selection.json")["instances"]))
        for r in rows:
            self.assertTrue(solved(r))
            self.assertLessEqual(r["seconds"],r["cap"])
            self.assertEqual(r["certificate"],"model" if r["status"]=="SAT" else "LRAT")
            self.assertRegex(r["sha256"],r"^[0-9a-f]{64}$")
            counts=r["counts"]
            if r["path"]=="modular":
                n,q=counts["groups"],counts["modulus"]
                self.assertEqual(counts["columns"],comb(n,q))
                span=sum(e[-1]-e[0] for e in combinations(range(n),q))
                expected=q*(3*n+1)+2*n+1+(8*q-q*q)*comb(n,q)+8*q*span
                self.assertEqual(counts["proof_steps"],expected)
            if r["path"]=="colour-hall":
                n,k=counts["lifted"],counts["hall"]-1
                prefix=(k+1)*(k*(4*n+1)+n+1)+k*comb(k+1,2)*(n*n+n+1)
                self.assertEqual(3*(counts["proof_steps"]-prefix),11*k**3-6*k*k-2*k)

    def test_schedule_and_receipts(self):
        receipts = read("receipts.json")
        self.assertEqual(receipts["archive_status"],"collected")
        self.assertEqual(receipts["freeze_sha256"],sha(HERE/"freeze.json"))
        inputs = set()
        pairs = []
        for i, receipt in zip(range(2),receipts["shards"],strict=True):
            self.assertEqual(receipt["shard"],i)
            self.assertEqual(receipt["file"],f"results12-{i}.json")
            self.assertRegex(receipt["sha256"],r"^[0-9a-f]{64}$")
            self.assertEqual(receipt["inputs_sha256"],sha(HERE/f"inputs{i}.json"))
            lock = read(f"inputs{i}.json")
            self.assertEqual(lock["selection"],sha(HERE/"selection.json"))
            for a,b in zip(panel.cases(i),lock["instances"],strict=True):
                self.assertEqual(a,{k:b[k] for k in a})
                for k in ("sha256","xz_sha256"):
                    self.assertRegex(b[k],r"^[0-9a-f]{64}$")
                inputs.add(b["sha256"])
            schedule = run.order(lock["instances"])
            self.assertEqual(receipt["trial_log_lines"],len(schedule))
            self.assertEqual(len(schedule),70)
            pairs.extend((case["gbd"],e) for case,e in schedule)
        self.assertEqual(len(inputs),20)
        self.assertCountEqual(pairs,[(x["gbd"],e) for x in read("selection.json")["instances"]
                                    for e in report.ENGINES])

    def test_matrix(self):
        self.assertEqual(len(report.records()),140)
        for i in (0,1):
            lock = read(f"inputs{i}.json")
            archive = read(f"results12-{i}.json")
            env = archive["environment"]
            self.assertEqual((env["shard"],env["order_seed"]),(i,run.SEED))
            self.assertEqual(env["inputs"],sha(HERE/f"inputs{i}.json"))
            self.assertEqual(env["runner"],sha(HERE/"run.py"))
            self.assertEqual(env["freeze"],sha(HERE/"freeze.json"))
            self.assertEqual(len(set(env["cpus"])),10)
            scheduled = run.order(lock["instances"])
            self.assertEqual(len(scheduled),70)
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
                    fmt = "DRAT" if e in ("ae","kissat","atlas-ae","atlas-kissat") and r["stage"] not in ("applied","front") else "LRAT"
                    self.assertEqual(r["certificate"],"model" if r["status"]=="SAT" else fmt)
                else:
                    self.assertEqual(r["par2"],120)
                if r.get("stage")=="applied":
                    self.assertEqual(r["backend"],"cadical")
                    self.assertIn(e,report.ARMS)

    def test_incremental_replays(self):
        rows=report.records()
        evidence=read("confirmed.json")
        proofs=[x for x in evidence if "option" not in x]
        wins,losses,both,neither,_=report.comparison(rows,"atlas","previous")
        self.assertEqual((len(wins),len(losses),both,neither),(2,0,11,7))
        self.assertCountEqual([x["gbd"] for x in wins],[x["gbd"] for x in proofs])
        for item in proofs:
            for r in rows:
                if r["gbd"]!=item["gbd"]:
                    continue
                if r["engine"] in ("atlas","atlas-ae","atlas-kissat"):
                    self.assertEqual((r["path"],r["sha256"],r["proof_bytes"]),
                                     (item["path"],item["sha256"],item["proof_bytes"]))
                else:
                    self.assertEqual(r["status"],"TIMEOUT")
        modular=next(x for x in proofs if x["path"]=="modular")
        n,q=modular["groups"],modular["modulus"]
        span=sum(e[-1]-e[0] for e in combinations(range(n),q))
        self.assertEqual(modular["steps"],q*(3*n+1)+2*n+1+(8*q-q*q)*comb(n,q)+8*q*span)
        probe=next(x for x in evidence if x.get("option")=="--parity-core")
        self.assertEqual(probe["status"],"UNSAT")
        self.assertEqual([x["status"] for x in rows if x["gbd"]==probe["gbd"]],["TIMEOUT"]*7)
        auto=read("automatic.json")
        for key in ("gbd","status","steps","core","sha256"):
            self.assertEqual(auto[key],probe[key])
        self.assertLessEqual(auto["seconds"],auto["cap"])
        self.assertGreater(auto["check_s"],0)

    def test_report(self):
        self.assertEqual((HERE/"RESULTS.md").read_text(encoding="utf-8"),report.render())
