"""Lightweight checks on the archived ordered-packing experiment."""
from itertools import permutations
import json
from pathlib import Path
import unittest

from ..atlas24.census import selected
from .controls import possible
from .study import components, count


class Evidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data=json.loads(Path(__file__).with_name("results.json").read_bytes())
        cls.runs=cls.data["runs"]

    def test_pins_and_deletion(self):
        items={r["family"]:r for r in selected()}
        word=self.data["audit"]["word"]
        self.assertEqual(len(word),33)
        self.assertEqual(word[:4],"1234")
        self.assertEqual(self.runs["current"]["input"],items["minimal-superpermutation"]["sha256"])
        self.assertEqual(self.data["puzzle"]["input"],items["sliding-puzzle"]["sha256"])
        for run in ("prior","disabled"):
            self.assertEqual(self.runs[run]["path"],"miss")
        self.assertEqual(self.runs["no_blocker"]["word"],word)
        self.assertNotEqual(self.runs["no_pins"]["word"][:4],"1234")
        words={"".join(p) for p in permutations("1234")}
        for run in ("no_blocker","no_pins"):
            x=self.runs[run]["word"]
            self.assertLessEqual(words,{x[t:t+4] for t in range(30)})

    def test_independent_lag_count(self):
        words={"".join(p) for p in permutations("1234")}
        audit=self.data["audit"]
        for lag in (1,2):
            part,arcs=components(words,lag)
            self.assertEqual(arcs,audit["lag_le_"+str(lag)]["arcs"])
            self.assertEqual(len(set(part.values())),6 if lag==1 else 1)
        self.assertEqual(count(words,30),audit["tight"])
        self.assertEqual(count(words,29),audit["short"])
        self.assertEqual(audit["tight"]["solutions"],[audit["word"]])
        self.assertFalse(audit["short"]["solutions"])
        self.assertEqual(audit["zero_spare_entries"],["1234","2314","3124","1234"])

    def test_proof_accounting(self):
        for run in ("current","renamed","reversed","short"):
            r=self.runs[run]
            self.assertEqual((r["patterns"],r["groups"]),(24,6))
            self.assertEqual(sum(r["strict"].values()),r["proof_steps"])
            self.assertEqual(len(bytes.fromhex(r["proof"])),32)
            k=r["columns"]+1
            self.assertGreater(r["proof_steps"],(11*k**3-6*k*k-2*k)//3)
        self.assertEqual(self.runs["short"]["nodes"],1)
        self.assertEqual(self.runs["current"]["proof_steps"],146730)
        self.assertEqual(self.runs["current"]["nodes"],self.runs["reversed"]["nodes"])

    def test_setup_controls(self):
        for m in (5,6):
            sat=sum(possible(m,x) for x in range(1<<m))
            self.assertEqual(self.data["controls"][str(m)],{"sat":sat,"unsat":2**m-sat})

    def test_planning_budget(self):
        puzzle=self.data["puzzle"]
        self.assertEqual(puzzle["fixed"]["status"],"TIMEOUT")
        self.assertEqual(puzzle["adaptive"]["status"],"SAT")
        self.assertEqual(puzzle["adaptive"]["stages"][0]["stats"]["planning_extension"],1)
        for report in self.data["controller"].values():
            self.assertEqual(report["status"],"UNSAT")
            self.assertNotIn("planning_extension",report["stages"][0]["stats"])
