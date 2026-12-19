"""Audit the structural census and paired retired measurements offline."""
from collections import Counter
import hashlib
import json
from pathlib import Path
import unittest

HERE=Path(__file__).parent
PANEL=HERE.parent/"atlas20"/"panel"


def read(path):
    return json.loads(path.read_bytes())


class EvidenceTests(unittest.TestCase):
    def setUp(self):
        lock=PANEL/"inputs.json"
        self.ids=[r["gbd"] for r in read(lock)["instances"]]
        self.census,self.norm,self.replay=[read(HERE/(s+".json")) for s in ("census","normalize","replay")]
        for report in (self.census,self.norm,self.replay):
            self.assertEqual(report["lock"],hashlib.sha256(lock.read_bytes().replace(b"\r\n",b"\n")).hexdigest())

    def test_perfect_matching(self):
        census=self.census["cases"]
        self.assertEqual([x["gbd"] for x in census],self.ids)
        self.assertEqual(sum(r["applied"] for r in census),0)
        self.assertTrue(all(r["indexed"] for r in census))
        x=next(x for x in census if x["gbd"].startswith("912b89dd"))
        m=x["matching"]
        self.assertEqual((m["sides"],m["edges"]),([19,18],171))
        widths={int(k):v for k,v in x["widths"].items() if int(k)>2}
        self.assertEqual(sum(widths.values()),sum(m["sides"]))
        self.assertEqual(sum(k*v for k,v in widths.items()),2*m["edges"])
        self.assertEqual(sum(k*(k-1)*v//2 for k,v in widths.items()),
                         sum(sum(d.values()) for d in m["shortest"]))
        slots=m["shortest"][1]
        self.assertEqual((slots["1"],sum(slots.values())),(303,775))
        self.assertEqual(sum(int(k)*v for k,v in slots.items() if k!="1"),1803)
        self.assertEqual(max(map(int,slots)),12)

    def test_normalization(self):
        ids=[t["gbd"] for t in self.census["cases"] if t["family"] in
             ("rubikcube","auto-correlation","perfect-matching")]
        self.assertEqual([x["gbd"] for x in self.norm["cases"]],ids)
        for t in self.norm["cases"]:
            self.assertEqual(t["raw"]["variables"]-t["fixed"]-t["aliases"],
                             t["normalized"]["variables"])
            self.assertEqual(t["normalized"]["xor_tables"],0)
        self.assertEqual([t["normalized"]["pairwise_eo"] for t in self.norm["cases"]],
                         [0,0,12,0,95,91])

    def test_replay(self):
        pinned=read(PANEL/"freeze.json")["binaries"]
        self.assertEqual(self.replay["previous"],pinned["20"])
        self.assertEqual(self.replay["checker"],pinned["lrat"])
        self.assertEqual([r["gbd"] for r in self.replay["cases"]],self.ids)
        self.assertEqual(self.replay["graphs"],[[sum(1<<(n*(n-1)//2) for n in range(7)),9006,6480],
                                                [20000,14414,7778]])
        for r in self.replay["cases"]:
            target=r["gbd"].startswith("912b89dd")
            runs=r["runs"]
            self.assertEqual(Counter(x["arm"] for x in runs),dict.fromkeys(("20","off","21"),5 if target else 1))
            proof=set()
            for t in runs:
                if target and t["arm"]=="21":
                    self.assertEqual(t["path"],"implied-hall")
                    s=t["stats"]
                    self.assertEqual((s["closure"],s["implied"],s["longest"]),(472,472,12))
                    self.assertEqual((s["groups"],s["hall"],s["columns"]),(19,19,18))
                    self.assertEqual((s["sparse_cells"],s["proof_steps"],t["bytes"]),(809,8398,395727))
                    self.assertEqual(t["digest"],"65e3cfa0bd03385b2ac902de575aeec489fa138f9abd94ae740d47593109b505")
                elif r["gbd"].startswith("116bae11"):
                    self.assertEqual((t["path"],t["bytes"]),("component-hall",284117))
                else:
                    self.assertEqual((t["path"],t["bytes"]),("miss",0))
                    continue
                self.assertGreater(t["check_s"],0)
                proof.add(t["digest"])
            self.assertLessEqual(len(proof),1)
