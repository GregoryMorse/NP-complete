"""Audit recorded proof counts and the longer panel plan without solving."""
from collections import Counter
import json
from pathlib import Path
import tempfile
import unittest

from np.native_sat.rewrite.run import screen
from np.tests.test_native_windows import steps, hall
from . import long_panel
from .replay import HERE, locked, sha


class Evidence(unittest.TestCase):
    def test_retired(self):
        path=HERE/"retired.json"
        self.assertEqual(sha(path),"a658e252fdb72a95c1ffc5262ebf6075c2e163de2bf2fee279170cec7d9fe361")
        data=json.loads(path.read_bytes())
        a,b,c,d=data["records"]
        for case,r in zip(locked(),data["records"],strict=True):
            self.assertEqual(case["gbd"],r["gbd"])
            self.assertEqual(sum(r["widths"].values()),case["m"])
        for r in (a,b):
            self.assertEqual((r["path"],r["status"],r["clique"]),("window-hall","UNSAT",12))
            self.assertEqual(r["widths"]["420"],420)
            self.assertEqual(r["widths"][str(r["windows"])],420)
            self.assertRegex(r["sha256"],"^[a-f0-9]{64}$")
            self.assertGreater(r["check_s"],0)
        self.assertEqual((a["anchors"],a["hall"],a["steps"]),(35,11,steps(12,3,35,12)))
        self.assertEqual((b["anchors"],b["hall"],b["steps"]),(0,12,hall(11)))
        self.assertEqual([c["status"],d["status"]],["UNKNOWN","UNKNOWN"])

    def test_plan(self):
        path=HERE/"long_plan.json"
        self.assertEqual(sha(path),"6394c613a7728e20dbb7ec53c9954c008db5c6774ca799dd1fbf00563af0a06a")
        data=json.loads(path.read_bytes())
        self.assertEqual(data["status"],"metadata only")
        self.assertEqual(data["arms"],long_panel.ARMS)
        self.assertEqual((data["solve_seconds"],data["check_seconds"]),(300,600))
        cases=data["instances"]
        self.assertEqual(len(cases)*len(data["arms"]),805)
        self.assertEqual(Counter(x["year"] for x in cases),{2023:88,2024:27})
        self.assertEqual(Counter(x["result"] for x in cases),{"sat":60,"unsat":55})
        self.assertEqual(len({x["family"] for x in cases}),16)
        self.assertTrue(long_panel.EXCLUDE.isdisjoint(x["family"] for x in cases))
        for key in ("gbd","isohash"):
            self.assertEqual(len({x[key] for x in cases}),115)
        for version in ("08","10","11","12"):
            other=HERE.parent/("atlas"+version)/"selection.json"
            for key in ("family","gbd","isohash"):
                excluded={c[key] for c in json.loads(other.read_bytes())["instances"]}
                self.assertTrue(excluded.isdisjoint(x[key] for x in cases))

    def test_large_screen(self):
        with tempfile.TemporaryDirectory() as work:
            path=Path(work)/"sample.cnf"
            for units,expected in [(15,0.15),(16,2.0),(210,2.0),(385,0.15)]:
                # The actual inputs exceed the small-input gate by size.
                path.write_bytes(b"p cnf 551880 7943730\n"+b"-1 0\n"*units+
                                 b"-1 2 0\n"*(512-units))
                self.assertEqual(screen(path),(expected,False))
