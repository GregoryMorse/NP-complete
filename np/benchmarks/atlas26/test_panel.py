"""Archive integrity and negative controls. No CNFs or native executables needed."""
from collections import Counter
import unittest

from . import dining, report


class DiagnosticTests(unittest.TestCase):
    def test_components(self):
        self.assertEqual(dining.components([(1, -2, 3), (2, 4), (5, 6), (-6, -7)]), {4:1, 3:1})

    def test_choice_paths_and_xor(self):
        # The 1/2 exclusion is indirect. The other two edges are direct.
        rows = [(-1,4), (-4,-2), (-1,-3), (-2,-3), (1,2,3),
                (5,6,7), (-5,-6,7), (-5,6,-7), (5,-6,-7), (8,9,10)]
        core, stats = dining.relax(rows)
        self.assertEqual(stats["eo"], 1)
        self.assertEqual(stats["retained"]["xor_tables"], 1)
        self.assertEqual(core, sorted(rows[:-1]))
        core, stats = dining.relax(rows[1:])
        self.assertNotIn((1,2,3), core)
        self.assertEqual(stats["eo"], 0)

    def test_saved_witness(self):
        item = report.read("dining")
        self.assertEqual(item["sha256"], dining.ITEM["sha256"])
        self.assertLessEqual(int(item["relaxation_model"],16).bit_length(), dining.ITEM["n"])
        self.assertGreater(item["false_rows"], 0)
        self.assertEqual(item["relaxation"]["rows"], 18307)


class ScoringTests(unittest.TestCase):
    def test_cost_statistics(self):
        self.assertEqual(report.summary(range(1,21)), [10.5, 19, 20])
        records = {("25-"+b,0):dict(stages=[dict(status="UNKNOWN", seconds=t)])
                   for b,t in zip(report.ENGINES,[.05, .001, .01])}
        self.assertEqual(report.overhead(records,"25",0), 10)
        records["25-ae",0]["stages"][0]["status"] = "TIMEOUT"
        self.assertEqual(report.overhead(records,"25",0), 10)
        records["25-cadical",0]["stages"][0]["status"] = "SAT"
        self.assertIsNone(report.overhead(records,"25",0))

    def test_no_credit_for_unverified_results(self):
        for status in report.MISSES:
            self.assertFalse(report.won(dict(status=status)))

    def test_metadata(self):
        cases, plan = report.audit_inputs()
        self.assertEqual(len(cases), 32)
        self.assertEqual(Counter(c["result"] for c in cases), dict(sat=16, unsat=16))
        self.assertEqual(len({c["family"] for c in cases}), 19)
        self.assertEqual(len(plan["arms"]), 9)


class ArchiveTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases, cls.plan, cls.by = report.checked()

    def test_report_reproduces(self):
        text = report.score(self.cases, self.plan, self.by)
        self.assertEqual(text, (report.HERE/"RESULTS.md").read_text(encoding="utf-8"))

    def test_strict_replay_matches_all_frontend_proofs(self):
        strict = report.read("strict-all")
        self.assertEqual(strict["measurements"], report.digest(report.HERE/"measurements.json"))
        by_id = {r["gbd"]:r for r in strict["records"]}
        expected = set()
        for row in self.by.values():
            if row["arm"].startswith("25-") and row.get("engine") == "front":
                expected.add(row["gbd"])
                check = by_id[row["gbd"]]
                self.assertEqual([row["proof_sha256"]], check["proofs"])
                self.assertEqual(sum(check["verified"].values()), row["stages"][0]["stats"]["proof_steps"])
        self.assertEqual(set(by_id), expected)
        self.assertEqual(len(expected), 7)

    def test_incremental_attribution(self):
        ids = range(len(self.cases))
        for engine, changes in zip(report.ENGINES, ((5,0), (3,0), (4,1))):
            a, b = "25-"+engine, "20-"+engine
            pairs = report.pairs(self.by, a, b, ids)
            self.assertEqual((pairs[True,False],pairs[False,True]), changes)
            self.assertFalse(report.pairs(self.by, a, engine, ids)[False,True])
            for i in ids:
                if report.won(self.by[a,i]) and not report.won(self.by[b,i]):
                    self.assertEqual(self.by[a,i]["engine"], "front")
        self.assertEqual(sum(all(report.overhead(self.by,v,i) is not None
                                 for v in report.VERSIONS) for i in ids), 25)

    def test_separate_cutoff_control(self):
        extra = report.read("cutoff")
        self.assertEqual(extra["measurements"], report.digest(report.HERE/"measurements.json"))
        self.assertEqual(extra["seconds"], 90)
        self.assertEqual([r["arm"] for r in extra["trials"]], ["ae","20-ae","25-ae"])
        for t in extra["trials"]:
            i = t["index"]
            self.assertEqual(t["gbd"], self.cases[i]["gbd"])
            self.assertTrue(t["gbd"].startswith("73ef1e87"))
            self.assertEqual((t["status"], t["certificate"]), ("UNSAT", "DRAT"))
            self.assertLess(t["seconds"], 60)
            self.assertEqual(t["proof_sha256"], self.by["20-ae",i]["proof_sha256"])
            self.assertEqual(self.by["25-ae",i]["status"], "TIMEOUT")

    def test_missing_and_duplicate(self):
        rows = list(self.by.values())
        for wrong in (rows[1:], rows+[rows[-1]]):
            with self.assertRaises(ValueError):
                report.validate(self.cases, self.plan, wrong)

    def test_reject_miscredit(self):
        rows = list(self.by.values())
        for status in ("SAT","UNSAT"):
            i = next(i for i,t in enumerate(rows) if t["status"]==status)
            for change in (dict(certificate=None), dict(seconds=61),
                           dict(gbd="0"*32), dict(status="SAT" if status=="UNSAT" else "UNSAT")):
                wrong = rows.copy()
                wrong[i] = dict(rows[i], **change)
                with self.assertRaises(ValueError):
                    report.validate(self.cases, self.plan, wrong)


if __name__ == "__main__":
    unittest.main()
