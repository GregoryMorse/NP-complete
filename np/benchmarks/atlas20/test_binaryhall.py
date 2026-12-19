"""Cross-check measurements without downloading benchmarks."""
import unittest

from .panel.report import HERE, checked, digest, read, score


class BinaryEvidence(unittest.TestCase):
    def test_sizes_and_threshold(self):
        data=read("../binaryhall")
        plan=read("freeze")
        self.assertEqual(data["front"],plan["binaries"]["20"])
        self.assertEqual(data["previous"],plan["binaries"]["156"])
        self.assertEqual(data["checker"],plan["binaries"]["lrat"])
        target=data["cases"][0]
        self.assertEqual(target["case"],"fa5c6d67")
        old=next(x for x in read("../../atlas13/long_inputs0")["instances"]
                 if x["gbd"].startswith(target["case"]))
        self.assertEqual(target["sha256"],old["sha256"])
        self.assertEqual(target["earlier"]["status"],"UNKNOWN")
        self.assertEqual(len({t["digest"] for t in target["trials"]}),1)
        self.assertEqual(len(target["trials"]),3)
        for c in data["cases"]:
            for trial in c["trials"]:
                s=trial["stats"]
                if c["case"]=="b8-k64-diff":
                    self.assertEqual((trial["status"],s["proof_steps"]),("UNKNOWN",0))
                    continue
                self.assertEqual(trial["status"],"UNSAT")
                self.assertTrue(trial["verified"])
                self.assertEqual(s["path"],"binary-hall")
                k=s["columns"]
                self.assertEqual(s["hall"],k+1)
                self.assertEqual(2*s["mutexes"],k*k*(k+1))
                self.assertEqual(6*(s["proof_steps"]-s["decoder"]),25*k**3-9*k*k-4*k)
                self.assertLessEqual(s["proof_steps"],1150000)
                if k==22:
                    self.assertEqual((s["proof_steps"],s["bit_fresh"]),(47881,8280))
                if s["bit_width"]==6:
                    self.assertEqual(s["proof_steps"],1114615)

    def test_arms_and_report(self):
        cases,plan,by=checked()
        self.assertEqual(len(by),102)
        self.assertEqual((len(cases),len({c["family"] for c in cases})),(17,9))
        for key in ("gbd","isohash"):
            self.assertEqual(len({c[key] for c in cases}),len(cases))
        for f in ("run.py","select_cases.py"):
            self.assertEqual(digest(HERE/f),plan["sources"][f])
        for i in range(len(cases)):
            trials=[by[arm,i] for arm in plan["arms"]]
            self.assertEqual(len({t["cpu"] for t in trials}),1)
            for t in trials:
                self.assertLessEqual(t["peak"],plan["bytes"])
                self.assertIn(t["status"],{"SAT","UNSAT","TIMEOUT","OOM","CHECK_TIMEOUT"})
                for stage in t["stages"]:
                    if stage["engine"]=="front":
                        self.assertEqual(stage["proof_mode"],"text")
                    else:
                        self.assertEqual(stage["proof_mode"],plan["arms"][t["arm"]][2])
                        advised=stage["stats"].get("advised",0)
                        self.assertEqual(advised%plan["advice_bytes"],0)
                        if stage["proof_mode"]!="binary-drop":
                            self.assertEqual(advised,0)
        self.assertEqual(score(cases,plan,by),(HERE/"RESULTS.md").read_text(encoding="utf-8"))
