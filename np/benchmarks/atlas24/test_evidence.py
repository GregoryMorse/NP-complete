"""Receipt integrity checks. Full regeneration is described in README.md."""
import json
from pathlib import Path
import unittest

from .census import selected
from .rup import validate

HERE=Path(__file__).parent


def read(name):
    return json.loads((HERE/name).read_bytes())


class Evidence(unittest.TestCase):
    def test_strict_replay(self):
        premises=[[1,2],[-1],[-2]]
        self.assertTrue(validate(premises,[b"4 0 2 3 1 0"]))
        for bad in (b"4 0 0",b"4 0 1 0",b"4 0 2 4 0",b"4 0 2 2 1 0",b"4 0 2 3 0"):
            with self.assertRaises(ValueError):
                validate(premises,[bad])

    def test_census(self):
        census=read("census.json")
        replay=read("replay.json")
        items={item["gbd"]:item for item in selected()}
        self.assertEqual(len(items),5)
        self.assertEqual(set(items),set(census))
        self.assertEqual(set(items),set(replay["cases"]))
        for key,item in items.items():
            rec=replay["cases"][key]
            self.assertEqual(rec["input"],item["sha256"])
            self.assertEqual(sum(census[key]["widths"].values()),item["m"])
            arms=rec["arms"]
            self.assertEqual(arms["prior"]["path"],"miss")
            old=arms["disabled"]
            cur=arms["current"]
            if key.startswith("e823"):
                self.assertEqual(census[key]["coloring"]["maximum_clique"],161)
                self.assertEqual(cur["proof"],old["proof"])
                self.assertEqual(cur["checked"],"LRAT")
                k=cur["clique"]-1
                self.assertEqual(k,16)
                self.assertEqual(cur["proof_steps"],(11*k**3-6*k*k-2*k)//3)
                continue
            self.assertEqual(old["path"],"miss")
            if item["result"]=="sat":
                self.assertEqual(cur["checked"],"model")
                self.assertEqual(cur["clauses"],item["m"])
                if cur["path"]=="planning":
                    self.assertEqual(census[key]["split_fanout"],{"27,27,27,27":32})
                    self.assertEqual((cur["horizon"],cur["wires"]),(32,130))
                    self.assertLessEqual(max(cur["forward_states"],cur["backward_states"]),500000)
                else:
                    self.assertEqual(cur["path"],"synchronization")
                    self.assertEqual((cur["horizon"],cur["wires"]),(1521,40))
            else:
                self.assertEqual(cur["path"],"miss")

    def test_controls(self):
        controls=read("replay.json")["controls"]
        self.assertEqual(len(controls),12)
        for label,case in controls.items():
            if label.endswith("-unsat"):
                self.assertEqual(case["path"],"separator")
                self.assertTrue(case["strict"])
                self.assertEqual(case["strict_rejections"],2)
                self.assertEqual(case["wrong"],"rejected")
                self.assertGreater(case["steps"],case["cuts"])
            else:
                self.assertEqual(case["checked"],"model")

    def test_binary(self):
        original=read("../atlas23/proofs.json")
        binary=read("binary-proofs.json")
        self.assertEqual(set(original["cases"]),set(binary["cases"]))
        self.assertEqual(original["checker"],binary["checker"])
        for gbd,v in binary["cases"].items():
            ref=original["cases"][gbd]
            self.assertEqual(v["input"],ref["input"])
            self.assertEqual(v["index"],ref["index"])
            self.assertEqual(v["decoded"],ref["proof"])
            self.assertEqual(v["verdict"],"VERIFIED")
            self.assertGreater(v["rejected_hint"],0)
            for name in ("additions","hints","fresh"):
                self.assertEqual(v["stages"]["final"][name],ref["stages"]["final"][name])
            self.assertLess(v["stages"]["final"]["bytes"]*2,v["decoded_bytes"])
