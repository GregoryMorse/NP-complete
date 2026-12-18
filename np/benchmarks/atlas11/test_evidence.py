"""Audit the archived rows and timing rules without running a solver."""
from collections import Counter
import unittest

from np.native_sat.build import sha
from . import panel, report, run
from .report import read, solved
from .discovery import panel as misses

HERE = panel.HERE


class Evidence(unittest.TestCase):
    def test_population(self):
        manifest = read("selection.json")
        self.assertEqual((manifest["previous"],manifest["current"]),(panel.old.SNAPSHOT,panel.old.CURRENT))
        self.assertEqual(manifest["retired"],sha(panel.old.HERE/"selection.json"))
        self.assertEqual(manifest["retired10"],sha(panel.previous_panel.HERE/"selection.json"))
        cases = manifest["instances"]
        self.assertEqual(Counter(x["result"] for x in cases),{"sat":30,"unsat":30})
        self.assertEqual(Counter(Counter(x["family"] for x in cases).values()),{1:6,2:9,3:12})
        self.assertEqual(cases,sorted(cases,key=lambda x:panel.rank(x["gbd"])))
        self.assertTrue(panel.EXCLUDE.isdisjoint(x["family"] for x in cases))
        previous = panel.old.cases(0)+panel.old.cases(1)+panel.previous_panel.cases(0)+panel.previous_panel.cases(1)
        for tag in ("gbd","isohash"):
            seen = {x[tag] for x in cases}
            self.assertEqual(len(seen),60)
            self.assertTrue(seen.isdisjoint(x[tag] for x in previous))

    def test_freeze(self):
        self.assertEqual(sha(HERE/"freeze.json"),"821417caebc3e95fd2a0d7647b542fd54b07cc261c34e34e34eebffadbdefc50")
        f = read("freeze.json")
        self.assertEqual((f["seconds"],f["cap_bytes"],f["check_seconds"],f["workers"]),
                         (60,12_000_000_000,300,10))
        self.assertEqual((f["solver_seed"],f["order_seed"]),(0,run.SEED))
        self.assertEqual(f["variants"],{k:list(v) for k,v in run.CONFIGS.items()})
        self.assertEqual(len(f["binaries"]),7)
        for path in ("selection.json","panel.py","run.py"):
            self.assertEqual(f["sources"]["np/benchmarks/atlas11/"+path],sha(HERE/path))
        previous = panel.old.HERE.parent/"atlas10"/"freeze.json"
        import json
        refs = json.loads(previous.read_bytes())["binaries"]
        for name in ("kissat-solver","ae-solver","lrat-check","drat-trim","cadical"):
            self.assertEqual(refs[name],f["binaries"][name])

        self.assertEqual(f["previous"]["atlas-front"],refs["atlas-front"])
        self.assertEqual(f["previous"]["atlas-rewrite"],refs["atlas-rewrite"])
        self.assertEqual(f["previous"]["run.py"],json.loads(previous.read_bytes())["sources"]["np/native_sat/rewrite/run.py"])

    def test_baseline(self):
        expected={x["gbd"] for x in misses()}
        self.assertEqual(len(expected),49)
        before, after = read("before.json"), read("after.json")
        for census in (before,after):
            self.assertCountEqual([x["gbd"] for x in census],expected)
        def plans(census):
            return {x["gbd"]: x["plan"] for x in census if "plan" in x}
        self.assertEqual(plans(before),plans(after))
        self.assertEqual(len(plans(after)),1)
        self.assertEqual(sum(bool(x.get("ir",{}).get("nodes")) for x in after),16)
        cases = read("retired11.json")["retired"]
        self.assertCountEqual([x["gbd"] for x in cases],expected)
        self.assertEqual(Counter(x["path"] for x in cases if solved(x)),
                         {"clique-hall":4,"colour-hall":1,"xor":1})
        for row in cases:
            if solved(row):
                self.assertEqual(row["certificate"],"model" if row["status"]=="SAT" else "LRAT")
                self.assertLessEqual(row["seconds"],row["cap"])
                self.assertRegex(row["sha256"],r"^[0-9a-f]{64}$")
        self.assertTrue(expected.isdisjoint(x["gbd"] for x in read("selection.json")["instances"]))

    def test_gate_diagnostic(self):
        from .diagnose import gate_counts
        xor = [(1,2,-3),(-1,2,3),(1,-2,3),(-1,-2,-3)]
        gate = [(-1,-3,4),(1,-4),(3,-4)]
        self.assertEqual(gate_counts(4,xor+gate+[(4,)]),
                         dict(inputs=2,units=1,depth=2,nonlinear_depth=1,xor=1,
                              binary_backed=1,max_direct_nonlinear_fanout=1))
        for invalid in [xor[:-1],xor[:-1]+xor[:1],xor+gate[:-1]]:
            with self.assertRaises(ValueError):
                gate_counts(4,invalid)

    def test_schedule_and_receipts(self):
        receipts = read("receipts.json")
        self.assertEqual(receipts["archive_status"],"collected")
        self.assertEqual(receipts["freeze_sha256"],sha(HERE/"freeze.json"))
        inputs = set()
        pairs = []
        for i, receipt in zip(range(2),receipts["shards"],strict=True):
            self.assertEqual(receipt["shard"],i)
            self.assertEqual(receipt["file"],f"results11-{i}.json")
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
            self.assertEqual(len(schedule),180)
            pairs.extend((case["gbd"],e) for case,e in schedule)
        self.assertEqual(len(inputs),60)
        self.assertCountEqual(pairs,[(x["gbd"],e) for x in read("selection.json")["instances"]
                                    for e in report.ENGINES])

    def test_matrix(self):
        self.assertEqual(len(report.records()),360)
        for i in (0,1):
            lock = read(f"inputs{i}.json")
            archive = read(f"results11-{i}.json")
            env = archive["environment"]
            self.assertEqual((env["shard"],env["order_seed"]),(i,run.SEED))
            self.assertEqual(env["inputs"],sha(HERE/f"inputs{i}.json"))
            self.assertEqual(env["runner"],sha(HERE/"run.py"))
            self.assertEqual(env["freeze"],sha(HERE/"freeze.json"))
            self.assertEqual(len(set(env["cpus"])),10)
            scheduled = run.order(lock["instances"])
            self.assertEqual(len(scheduled),180)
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

    def test_paired_results(self):
        rows = report.records()
        for arm, ref, wins, joint in (("atlas","previous",4,15), ("atlas","cadical",11,8),
                                     ("atlas-ae","ae",10,11)):
            w, l, b, _, _ = report.comparison(rows,arm,ref)
            self.assertEqual((len(w),len(l),b),(wins,0,joint))
            self.assertTrue(all(report.describe(x)!="fallback" for x in w))
        added = report.comparison(rows,"atlas","previous")[0]
        confirmed = read("confirmed.json")
        self.assertCountEqual([x["gbd"] for x in confirmed],[x["gbd"] for x in added])
        self.assertEqual(sorted(x["k"] for x in confirmed),[12,15,24,30])
        for proof in confirmed:
            k = proof["k"]
            self.assertEqual(3*proof["steps"],11*k**3-6*k**2-2*k)
            for r in rows:
                if r["gbd"]!=proof["gbd"]:
                    continue
                if r["engine"] in ("atlas","atlas-ae"):
                    self.assertEqual((r["status"],r["certificate"],report.describe(r)),
                                     ("UNSAT","LRAT","clique-hall"))
                    self.assertEqual((r["sha256"],r["proof_bytes"]),(proof["sha256"],proof["proof_bytes"]))
                else:
                    self.assertEqual(r["status"],"TIMEOUT")

    def test_report(self):
        self.assertEqual((HERE/"RESULTS.md").read_text(encoding="utf-8"),report.render())
