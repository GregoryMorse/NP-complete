"""Lightweight record checks. Run certify --panel for full LRAT replay."""
from itertools import product
import json
from pathlib import Path
import tempfile
import unittest

from .certify import read_input, report, LOCK

HERE = Path(__file__).parent


def read(name):
    return json.loads((HERE/name).read_bytes())


class Evidence(unittest.TestCase):
    def setUp(self):
        items = json.loads(LOCK.read_bytes())["instances"]
        self.items = {x["gbd"]:x for x in items if x["family"]=="rubikcube"}

    def test_sizes(self):
        prior = {x["gbd"]:x for x in read("../atlas22/study.json")}
        sizes = read("sizes.json")
        self.assertEqual(set(sizes),set(self.items))
        for gbd,row in sizes.items():
            cut = prior[gbd]["cut"]
            visits,pruned = row["visits"],row["pruned"]
            self.assertEqual(len(visits),cut+1)
            self.assertEqual(len(pruned),len(visits))
            self.assertEqual(visits[-1],1)
            self.assertEqual(visits[0]-pruned[0], row["cut_paths"])
            self.assertLessEqual(row["cut_states"],row["cut_paths"])
            self.assertLessEqual(row["cut_states"],row["relaxed"])
            self.assertEqual(row["relaxed"],prior[gbd]["analysis"]["boundary_states"])
            self.assertEqual(row["back_words"],[1,10,67,456,3094][:15-cut])
            self.assertEqual(row["back_states"],[1,10,67,456,3079][:15-cut])
            for i in range(cut+1):
                self.assertLessEqual(pruned[i],visits[i])
            for name,key in (("exact","cut_states"),("all","relaxed")):
                self.assertEqual(row[name]["leaves"],row[key]*456)
                self.assertLessEqual(row[name]["distinct"],row[name]["leaves"])
                self.assertEqual(row[name]["joins"],0)
            for name,size in (("edge",2048*495),("corner",2187*495)):
                ball = row[name]
                self.assertEqual(ball[0],1)
                self.assertEqual(ball,sorted(ball))
                self.assertEqual(ball[-1],size)

    def test_certificates(self):
        fast,raw = read("proofs.json"),read("raw.json")
        self.assertTrue(raw["raw"])
        self.assertFalse(fast["raw"])
        self.assertEqual(fast["emitter"],raw["emitter"])
        self.assertEqual(fast["checker"],raw["checker"])
        proofs = set()
        for archive in fast,raw:
            self.assertEqual(set(archive["cases"]),set(self.items))
            for gbd,rec in archive["cases"].items():
                item = self.items[gbd]
                self.assertEqual((rec["n"],rec["m"]),(item["n"],item["m"]))
                self.assertEqual(rec["input"],item["sha256"])
                self.assertEqual(rec["verdict"],"VERIFIED")
                self.assertTrue(0 < rec["rejected_hint"] <= rec["m"])
                self.assertEqual(len(bytes.fromhex(rec["proof"])),32)
                proofs.add(rec["proof"])
                stages = rec["stages"]
                for key in ("additions","bytes","hints"):
                    a = [stages[x][key] for x in ("suffix","tree","future","final")]
                    self.assertTrue(all(x<y for x,y in zip(a,a[1:])))
                join = stages["join"]
                self.assertEqual(join["front"],577368)
                self.assertLessEqual(join["exceptions"],join["pairs"])
                self.assertGreater(join["leaves"],0)
        self.assertEqual(len(proofs),4)
        for gbd,rec in fast["cases"].items():
            ref = raw["cases"][gbd]
            self.assertEqual(rec["index"],ref["index"])
            self.assertEqual(rec["stages"]["join"],ref["stages"]["join"])
            for name in ("bytes","hints"):
                self.assertLess(rec["stages"]["final"][name],ref["stages"]["final"][name])

    def test_selector_extension(self):
        # Even unrealizable symbol combinations have a valid assignment
        # of the fresh output. Only a selected term may force acceptance.
        for n in range(1,5):
            for values in product((False,True),repeat=2*n):
                tag,child = values[:n],values[n:]
                z = any(x and y for x,y in zip(tag,child))
                self.assertTrue(all(z or not x or not y for x,y in zip(tag,child)))
                self.assertTrue(not z or any(tag))
                for i in range(n):
                    self.assertTrue(not z or child[i] or any(tag[:i]+tag[i+1:]))

    def test_reject_malformed(self):
        with tempfile.TemporaryDirectory() as tmp:
            src = Path(tmp)/"bad.cnf"
            for clause in ("1 -1 0","3 0","0","1 2","1 0 2 0"):
                src.write_text("p cnf 2 1\n"+clause+"\n")
                with self.assertRaises(ValueError):
                    read_input(src)
        with self.assertRaises(ValueError):
            report(b"final additions 1")
