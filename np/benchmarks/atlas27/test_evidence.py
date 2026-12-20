"""Offline regression checks for the gate and finite-domain diagnostic."""
import json
import unittest

from .inputs import cases, HERE, CONTROL, GATES
from .bound import potentials


class Evidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads((HERE/"results.json").read_bytes())
        cls.records = cls.data["results"]

    def test_hashes_and_routing(self):
        old = json.loads((HERE.parent/"atlas25/results.json").read_bytes())
        self.assertEqual(self.data["prior"],old["front"])
        self.assertEqual(set(cases()),set(self.records))
        for key,item in cases().items():
            record = self.records[key]
            self.assertEqual(record["sha256"],item["sha256"])
            if key!=CONTROL:
                self.assertEqual(record["prior"]["path"],"miss")
            if "bits" in record:
                self.assertEqual(item["result"],"sat")
                self.assertLessEqual(int(record["bits"],16).bit_length(),item["n"])
                if key!=CONTROL:
                    self.assertEqual(record["disabled"]["path"],"miss")
                for t in record["trials"]:
                    self.assertGreater(t["check_seconds"],0)
            else:
                self.assertTrue(all(t["path"]=="miss" for t in record["trials"]))

    def test_charges(self):
        for key,height,lower in (("3dbec93f",36,36),("ceed053b",33,35),(CONTROL,32,32)):
            row = self.records[key]
            p = row["projection"]
            self.assertEqual(len(p["initial"]),24)
            self.assertEqual((p["control_states"],p["transitions"]),(25,80))
            self.assertEqual(sum(p["initial"]),lower)
            self.assertEqual(p["goals"],list(range(height%2,height+1,2)))
            self.assertEqual(p["excluded"],[t for t in p["goals"] if t<lower])
            self.assertEqual(len(row["trials"]),3)
            for trial in row["trials"]:
                self.assertEqual(trial["transport_bound"],lower)
                self.assertEqual(trial.get("horizon"),height if lower<=height else None)
        self.assertNotIn("bits",self.records["ceed053b"])

    def test_one_token_per_transition(self):
        # A cyclic shift moves all repeated lanes. Removing one charged arc
        # on a directed cycle gives a total cost of one, whichever arc it is.
        ops=[(0,0,list(range(10)),list(range(1,24))+[0])]
        initial=list(range(24))
        for i in range(24):
            result=potentials(ops,(0,initial),(0,[23]+initial[:-1]),[i])
            self.assertEqual(result["bound"],1)
        with self.assertRaises(ValueError):
            potentials(ops,(0,initial),(0,initial),[24])

    def test_window_word(self):
        r=self.records["97f2d368"]
        bits=int(r["bits"],16)
        codes=[bits>>j & 15 for j in range(0,84,4)]
        self.assertTrue(set(codes)<={0,1,3,7,15})
        word="".join(str(1+b.bit_count()) for b in codes)
        self.assertEqual(word,"123451234152341253412")
        covers={word[j:j+5] for j in range(17) if len(set(word[j:j+5]))==5}
        self.assertEqual(len(covers),15)
        self.assertEqual(r["density"]["positive"],0)
        for t in r["trials"]:
            self.assertEqual((t["path"],t["columns"],t["distinct"]),("window-model",17,15))

    def test_circuit_profiles(self):
        for key in GATES:
            r = self.records[key]
            g = r["gates"]
            self.assertLessEqual(g["active"]+g["fixed"],r["n"])
            self.assertLessEqual(g["and2"],g["and"])
            self.assertLessEqual(g["dag"],g["unique_drivers"])
            self.assertEqual(g["repeated_var_rows_skipped"],0)
            self.assertLessEqual(g["xor2_with_and2"],g["xor2"])
            self.assertEqual(g["xor3"],0)

    def test_search_did_not_solve(self):
        experiments = json.loads((HERE/"search.json").read_bytes())
        for key,count,best in (("eb8a25e0",421,6),("bd3f31c8",59,2)):
            d=self.records[key]["density"]
            self.assertEqual((d["covered"],d["overlapping"]),(d["variables"],0))
            rows=experiments[key]
            self.assertEqual([x["seed"] for x in rows],list(range(5)))
            self.assertTrue(all(x["domains"]==count and "bits" not in x for x in rows))
            self.assertEqual(min(x["violations"] for x in rows),best)
