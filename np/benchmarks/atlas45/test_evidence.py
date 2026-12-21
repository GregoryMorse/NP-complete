"""Audit receipts, pairing, replay totals and per-pass signed overlaps offline."""
from collections import Counter
import gzip
from hashlib import sha256
from itertools import product
import json
import unittest

from np.benchmarks.atlas43.report import read as old
from .report import ROOT, CIRCUITS, MULTIPLIERS, UNSAT, cases, read, render, rows, target_summary
from .verify import overlap


def digest(path):
    return sha256((ROOT/path).read_bytes()).hexdigest()


class Evidence(unittest.TestCase):
    def test_receipts(self):
        for file,h in read("receipts")["sha256"].items():
            self.assertEqual(digest(file),h,file)
        for tag,key,file in [
            ("target0","runner","target.py"),("target1","runner","target.py"),
            ("compare","source","sweep.cpp"),("compare","runner","compare.py"),
            ("observed","source","observe.py"),("depth","source","depth.py"),
            ("checked","runner","verify.py"),("checked","observed","observed.json"),
            ("columns","source","columns.py"),("columns","cuts","cuts.cpp"),
            ("extend","source","extend.py")]:
            self.assertEqual(read(tag)[key],digest(file))
        for tag in ("target0","target1","compare"):
            self.assertTrue(read(tag)["binaries"].items()<=old("freeze")["binaries"].items())
        self.assertEqual(read("columns")["checker"],old("freeze")["binaries"]["lrat"])
        self.assertEqual(render().encode(),(ROOT/"RESULTS.md").read_bytes())

    def test_target(self):
        self.assertCountEqual([(t["index"],t["seed"],t["arm"]) for t in rows()],
                              product(UNSAT,(0,1),("default","target2")))
        for j in (0,1):
            lock=read("target"+str(j))
            self.assertEqual((lock["cap"],lock["seconds"],lock["check"]),(4000000000,60,180))
            runs=lock["trials"]
            for a,b in zip(runs[::2],runs[1::2],strict=True):
                for key in ("index","cpu","seed","gbd"):
                    self.assertEqual(a[key],b[key])
                self.assertIn(a["index"],UNSAT[j::2])
                self.assertEqual(a["gbd"],cases[a["index"]]["gbd"])
                first=int(sha256(a["gbd"].encode()).hexdigest(),16)%2 ^ a["seed"]
                self.assertEqual(a["arm"],("default","target2")[first])
        for r in rows():
            self.assertIn(r["status"],("UNSAT","TIMEOUT","OOM"))
            if r["status"]=="UNSAT":
                self.assertEqual(r["certificate"],"LRAT")
                self.assertGreater(r["check_seconds"],0)
                self.assertLessEqual(r["seconds"],60)
                self.assertRegex(r["proof_sha256"],"^[a-f0-9]{64}$")
        self.assertEqual([x[2:7] for x in list(target_summary())[-2:]],[[19,0,0,85,10],[18,2,3,86,10]])

    def test_wire_projections(self):
        runs=read("compare")["trials"]
        self.assertCountEqual([(t["index"],t["arm"]) for t in runs],
                              product(CIRCUITS+MULTIPLIERS,("cadical","kissat","rup","full")))
        for i in CIRCUITS+MULTIPLIERS:
            self.assertEqual(len({t["cpu"] for t in runs if t["index"]==i}),1)
        self.assertEqual(Counter(t["status"] for t in runs),{"TIMEOUT":28})
        checked=read("checked")
        self.assertEqual(checked["binary"],read("compare")["sweep"])
        timed={(t["index"],t["arm"]):t["projection"].copy() for t in runs if "projection" in t}
        self.assertEqual(sum(r["steps"] for r in timed.values()),1113862)
        for first,second in zip(read("replay")["records"],checked["records"],strict=True):
            stats=timed.pop((second["index"],second["mode"]))
            for s in (first["stats"],second["stats"],stats):
                s.pop("seconds")
            self.assertEqual(stats,second["stats"])
            self.assertEqual(first,second)
            self.assertEqual(stats["merged"],stats["structural"]+stats["semantic"])
            self.assertEqual(stats["attempts"],stats["merged"]+stats["failed"])
        self.assertFalse(timed)

    def test_overlaps(self):
        data=json.loads(gzip.decompress((ROOT/"links.json.gz").read_bytes()))
        observers={r["index"]:r for r in read("observed")["records"]}
        for t in read("checked")["records"]:
            i=t["index"]
            observed=data[f"events-{i}.json"]
            self.assertEqual(sha256(observed.encode()).hexdigest(),observers[i]["sha"])
            events=json.loads(observed)
            merges=data[f"{i}-{t['mode']}"]
            self.assertEqual(sha256(merges.encode()).hexdigest(),t["merges"])
            links=[tuple(map(int,l.split()[:2])) for l in merges.splitlines()]
            self.assertEqual(len(links),t["stats"]["merged"])
            for name in ("congruence","sweep"):
                self.assertEqual(len(events[name]),observers[i][name])
                self.assertEqual(overlap(events[name],links),t[name])
            self.assertEqual(overlap(events["sweep"]+events["congruence"],links),t["either"])
        self.assertEqual(read("depth")["pairs"],72679)
        self.assertEqual(read("depth")["direct"],72679)

    def test_columns(self):
        records=read("columns")["records"]
        self.assertEqual([r["index"] for r in records],MULTIPLIERS)
        for r in records:
            self.assertEqual(sum(r["checked"].values()),r["steps"])
            self.assertEqual(r["challenge"]["steps"],r["checked"]["rup"]+2*r["equivalences"]+1)
            self.assertEqual(r["gbd"],cases[r["index"]]["gbd"])
            self.assertRegex(r["challenge"]["lrat"],"^[a-f0-9]{64}$")
        self.assertEqual(sum(sum(r["linked"].values()) for r in records),1084)
        self.assertEqual(sum(r["equivalences"] for r in records),6273)
        tests=read("extend")["trials"]
        self.assertCountEqual([(t["index"],t["arm"]) for t in tests],product(MULTIPLIERS,("canonical","tables")))
        for t in tests:
            self.assertEqual((t["status"],t["collision_groups"]),("TIMEOUT",0))
