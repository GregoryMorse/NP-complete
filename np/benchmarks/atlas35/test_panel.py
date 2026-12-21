"""Protocol invariants and deliberate archive corruptions for study 35."""
import copy
import unittest

from np.benchmarks.atlas33.audit import digest, hit
from .audit import audit_inputs, checked, HERE, PANEL, read
from .report import score


class Design(unittest.TestCase):
    def test_draw(self):
        cases, plan = audit_inputs()
        self.assertEqual(len({r["family"] for r in cases[:32]}), 17)
        self.assertEqual(len({r["family"] for r in cases[32:]}), 7)
        self.assertEqual(sum(r["result"] == "sat" for r in cases[:32]), 13)
        self.assertEqual(sum(r["result"] == "sat" for r in cases[32:]), 4)
        self.assertEqual(plan["shards"], [list(range(32)), list(range(32,61))])
        self.assertEqual(plan["seconds"], 60)
        self.assertEqual(plan["check_s"], 180)
        self.assertEqual(plan["bytes"], 4_000_000_000)
        self.assertEqual([plan[k] for k in ("front_ms","binary_ms","support_ms","transport_ms")],
                         [100,600,6000,3000])

    def test_extensions(self):
        trial = dict(stages=[dict(engine="front", stats=dict(support_extension=1))])
        for version in (PANEL.old, PANEL.new):
            self.assertEqual(PANEL.extension(dict(trial,arm=version+"-ae")), "support")
        with self.assertRaises(ValueError):
            PANEL.extension(dict(trial,arm=PANEL.off))
        trial["stages"][0]["stats"]["binary_extension"] = 1
        with self.assertRaises(ValueError):
            PANEL.extension(dict(trial,arm=PANEL.new+"-ae"))


class Results(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases, cls.plan, cls.by = checked()

    def test_report(self):
        self.assertEqual(len(self.by),610)
        self.assertEqual(score(self.cases,self.plan,self.by),
                         (HERE/"RESULTS.md").read_text(encoding="utf-8"))

    def test_incomplete_or_duplicate_matrix(self):
        rows = list(self.by.values())
        for broken in (rows[:-1], rows+[rows[-1]]):
            with self.assertRaises(ValueError):
                PANEL.validate(self.cases,self.plan,broken)

    def test_invalid_certificates(self):
        trial = next(t for t in self.by.values() if hit(t) and t["status"]=="UNSAT")
        for diff in (dict(certificate="model"),dict(proof_sha256="invalid"),
                     dict(seconds=61),dict(index=-1),dict(trace_bytes=0)):
            with self.assertRaises(ValueError):
                PANEL.validate(self.cases,self.plan,[dict(t,**diff) if t is trial else t
                                                      for t in self.by.values()])
        altered = copy.deepcopy(self.by)
        altered[trial["arm"],trial["index"]]["proof_sha256"] = "0"*64
        with self.assertRaises(ValueError):
            PANEL.audit_replay(self.cases,self.plan,altered)

    def test_profile(self):
        data = read("profile")
        self.assertEqual(data["script"],digest(HERE/"profile.py"))
        self.assertEqual(data["measurements"],digest(HERE/"measurements1.json"))
        for i,r in enumerate(data["records"],32):
            case = self.cases[i]
            self.assertEqual(r["gbd"],case["gbd"])
            self.assertEqual(sum(r["widths"].values()),case["m"])
            self.assertLessEqual(r["active"],case["n"])
            self.assertEqual("direct" in r,not any(hit(self.by[a,i]) for a in PANEL.all
                                                    if a.startswith(PANEL.new+"-")))
        self.assertEqual(len(data["records"]),29)
        self.assertEqual([c["mode"] for c in data["controls"]],
                         ["original","unpadded","complemented"])
        self.assertEqual([c["clauses"] for c in data["controls"]],[26968,26866,26866])
        self.assertEqual(len({c["sha256"] for c in data["controls"]}),3)
        for c in data["controls"]:
            self.assertEqual((c["status"], c["path"]), ("UNSAT","omission-hall"))
            self.assertEqual(sum(c["strict"][k] for k in ("rup","rat","pure")),151007)
        old = read("../atlas34/measurements")["cases"]["0fa86232"]["direct"]
        self.assertEqual(data["controls"][0]["proof"],old["digest"])

    def test_paired_gains(self):
        for backend in PANEL.engines:
            for i in range(32):
                for version in (PANEL.old, PANEL.new):
                    self.assertFalse(hit(self.by[version+"-"+backend,i]))
            fresh = PANEL.new+"-"+backend
            old = PANEL.old+"-"+backend
            focus = self.plan["shards"][1]
            extra = {self.cases[i]["gbd"][:8] for i in focus
                     if hit(self.by[fresh,i]) and not hit(self.by[old,i])}
            self.assertEqual(extra,{"65ff9156","d518d21a","8d458780","d7f381cd","fe8b1ef7"})
        self.assertFalse(any(PANEL.extension(t) for t in self.by.values()))

    def test_timing_controls(self):
        for shard in range(2):
            data = read(f"cutoff{shard}")
            self.assertEqual(data["script"],digest(HERE/"cutoff.py"))
            self.assertEqual(data["measurements"],digest(HERE/f"measurements{shard}.json"))
            self.assertEqual(data["concurrent"],shard==0)
            rows = data["trials"]
            self.assertEqual(len(rows),3 if shard else 6)
            if shard == 0:
                self.assertEqual([r["cpu"] for r in rows],list(range(54,60)))
                self.assertEqual([r["arm"] for r in rows],
                                 [prefix+b for b in ("kissat","cadical") for prefix in ("","30-","31-")])
                self.assertEqual({r["gbd"][:8] for r in rows},{"df4c86b3","e47586f8"})
                self.assertEqual([r["certificate"] for r in rows],["model"]*3+["LRAT"]*3)
                self.assertEqual(len({r["proof_sha256"] for r in rows[3:]}),1)
                self.assertTrue(all(0<r["seconds"]<60 for r in rows))
            else:
                direct, = [r["direct"] for r in read("profile")["records"]
                           if r["gbd"].startswith("eaf2f080")]
                self.assertEqual(direct["path"],"activation-hall")
                self.assertEqual(sum(direct["strict"][k] for k in ("pure","rup","rat")),34083)
                for r in rows:
                    self.assertEqual(r["proof_sha256"],direct["proof"])
                    self.assertEqual(r["certificate"],"LRAT")
                    self.assertTrue(.1<r["seconds"]<.6)
