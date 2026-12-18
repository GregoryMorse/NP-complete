"""Cross-check the archived trial matrices and certificates without native solvers."""
from collections import Counter
import json
import unittest

from np.native_sat.build import sha
from .compare import order
from .inspect_cnf import PANEL
from .report import HERE, LABELS, read, render, rows


def pair(name):
    return read(name+"0.json")+read(name+"1.json")


class Evidence(unittest.TestCase):
    def test_trials(self):
        for i in range(2):
            path=PANEL/f"inputs{i}.json"
            cases=json.loads(path.read_bytes())["instances"]
            actual={r["gbd"]:r for r in cases}
            want=[(r["gbd"],e) for r,e in order(cases)]
            for phase in ("compare","pilot","repeat"):
                data=read(f"{phase}{i}.json")
                env=data["environment"]
                self.assertEqual((env["shard"],env["inputs"]),(i,sha(path)))
                if phase=="compare":
                    self.assertEqual(env["runner"],sha(HERE/"compare.py"))
                    self.assertEqual(env["freeze"],sha(HERE/"comparison-freeze.json"))
                    expected=want
                else:
                    if phase=="pilot":
                        self.assertEqual(env["freeze"],sha(HERE/"pilot-freeze.json"))
                    else:
                        self.assertEqual(env["sources"]["repeat.py"],sha(HERE/"repeat.py"))
                    expected=[(k,"atlas09" if phase=="pilot" else "factor-fixed") for k in actual]
                records=data["records"]
                self.assertEqual([(r["gbd"],r["engine"]) for r in records],expected)
                for r in records:
                    case=actual[r["gbd"]]
                    self.assertEqual(r["family"],case["family"])
                    self.assertIn(r["cpu"],env["cpus"])
                    self.assertLess(r["start"],r["end"])
                    self.assertFalse(r["oom"])
                    self.assertLessEqual(r["peak"],12_000_004_096)
                    if r["status"] in ("SAT","UNSAT"):
                        self.assertEqual(case["result"],r["status"].lower())
                        self.assertLessEqual(r["seconds"],60)
                        self.assertLessEqual(r["check_s"],300)
                        self.assertEqual(r["par2"],r["seconds"])
                        self.assertRegex(r["sha256"],r"^[a-f0-9]{64}$")
                        kind="DRAT" if r["backend"] in ("kissat","ae") else "LRAT"
                        self.assertEqual(r["certificate"],kind if r["status"]=="UNSAT" else "model")
                    else:
                        self.assertEqual(r["par2"],120)
                        if r["status"]=="ERROR":
                            self.assertEqual(r["engine"],"factor")
                            self.assertIn(r["family"],("cardinality-constraints","or_randxor"))
                        else:
                            self.assertEqual(r["status"],"TIMEOUT")

    def test_totals(self):
        results=rows()
        self.assertEqual(len(results),308)
        self.assertEqual(Counter(r["engine"] for r in results),{e:44 for e in LABELS})
        verified=Counter(r["engine"] for r in results if r["status"] in ("SAT","UNSAT"))
        self.assertEqual(verified,dict(zip(LABELS,[5,4,9,11,12,14,6],strict=True)))
        self.assertEqual(render(),(HERE/"RESULTS.md").read_text(encoding="utf-8"))
        self.assertEqual(len(pair("timing")),15)
        self.assertEqual(sum(r["engine"]=="atlas09" and r["stage"]=="cap" for r in results),4)
        self.assertEqual(read("repair0.json")["raw"],read("factor0.json")["proof_sha256"])
        self.assertEqual(read("repair0.json")["changed"],394)
        self.assertEqual(read("factor1.json")["extra"],102)

    def test_models_and_proof(self):
        self.assertEqual(read("structure0.json")["binary-tree-parity"]["models"],1)
        self.assertEqual(read("structure1.json")["linear-equations"]["models"],3**40)
        sub=next(r for r in rows() if r["engine"]=="atlas09" and r["family"]=="or_randxor")
        replay=next(r for r in pair("replay") if r["family"]=="or_randxor")
        self.assertEqual(replay["sha256"],sub["sha256"])
        self.assertEqual(replay["or_steps"],3*572+307*22+293*16)
        self.assertEqual(replay["proof_steps"],18916)
        self.assertEqual(replay["core_rows"],190)
