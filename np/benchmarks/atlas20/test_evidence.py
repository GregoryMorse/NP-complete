"""Offline checks for the retired probes. The original scoreboard stays frozen."""
from collections import Counter
import json
from pathlib import Path
import unittest

from np.benchmarks.atlas13.long_report import archive, read
from .interval import panel


class Evidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        here = Path(__file__).parent
        cls.probes = json.loads((here/"diagnostics.json").read_bytes())
        cls.intervals = json.loads((here/"interval.json").read_bytes())
        cls.old = archive()
        cls.runs = {(r["key"], r["mode"], r["action"]): r for r in cls.probes["trials"]}

    def test_pins(self):
        manifest = {c["gbd"][:8]:c for i in [0,1] for c in read(f"long_inputs{i}.json")["instances"]}
        for k, digest in self.probes["inputs"].items():
            self.assertEqual(digest, manifest[k]["sha256"])
        freeze = read("long_freeze.json")["binaries"]
        for name, old in zip(("cadical","kissat","ae","lrat","drat"),
                             ("cadical","kissat-solver","ae-solver","lrat-check","drat-trim"), strict=True):
            self.assertEqual(self.probes["binaries"][name], freeze[old])
        self.assertEqual(self.intervals["checker"], freeze["lrat-check"])
        self.assertNotEqual(self.intervals["front"], freeze["atlas-front"])

    def test_replays(self):
        cases = {c["gbd"]:c for c in panel()}
        rows = self.intervals["cases"]
        self.assertCountEqual([r["gbd"] for r in rows], list(cases))
        self.assertEqual(len(rows), 20)
        old = [r["status"] for (g, _), r in self.old.items() if g in cases]
        self.assertEqual(Counter(old), {"TIMEOUT": 140})
        for r in rows:
            a = r["audit"]
            self.assertEqual((r["path"],r["status"]), ("component-hall","VERIFIED"))
            self.assertLessEqual(r["seconds"],r["cap"])
            self.assertGreater(r["check_s"],0)
            self.assertEqual(len(bytes.fromhex(r["sha256"])),32)
            self.assertEqual(a["matched"], a["rows"]-1)
            self.assertEqual(a["matched_without_units"], a["rows"]-max(1,a["units"]))
            self.assertEqual(len(set(a["core_ids"])),a["slots"]+1)
            self.assertTrue(a["pure_cover"])
            self.assertEqual(a["used"]+a["ignored"]+a["rows"],cases[r["gbd"]]["m"])
        self.assertEqual(sum(r["audit"]["units"]>0 for r in rows),17)
        self.assertEqual(sum(r["audit"]["missing_pairs"]>0 for r in rows),17)
        self.assertEqual(sum(r["steps"] for r in rows),752669)
        self.assertEqual(sum(r["fresh"] for r in rows),36690)
        first = next(r for r in rows if r["gbd"].startswith("18416a9a"))
        a = first["audit"]
        self.assertEqual((a["rows"],a["matched"],a["slots"],a["occupied"],a["missing_pairs"]),
                         (84,83,65,1414,0))
        self.assertEqual((first["steps"],first["fresh"]),(93580,3733))

    def test_essential_demands(self):
        models = json.loads(Path(__file__).with_name("models.json").read_bytes())
        self.assertCountEqual(models, [r["gbd"] for r in self.intervals["cases"]])
        for r in self.intervals["cases"]:
            item = models[r["gbd"]]
            self.assertEqual(item["deletions"], len(r["audit"]["core_ids"]))
            self.assertEqual(item["units"], r["audit"]["units"])
            self.assertEqual(len(bytes.fromhex(item["sha256"])),32)
        self.assertEqual(sum(r["deletions"] for r in models.values()),1032)
        self.assertEqual(sum(r["units"] for r in models.values()),28)

    def test_identical_traces(self):
        self.assertEqual(len(self.probes["drat"]),3)
        for key, counts in self.probes["drat"].items():
            g, engine = key.split("-")
            original, = [r for (h, e), r in self.old.items() if h.startswith(g) and engine==e]
            run = self.runs[g,engine,"solve"]
            self.assertEqual(original["status"], "CHECK_TIMEOUT")
            self.assertEqual(run["sha256"],original["unchecked_sha256"])
            self.assertEqual(run["bytes"],original["proof_bytes"])
            self.assertGreater(counts["deletions"],0)
            self.assertEqual(counts["empty"],1)
            self.assertEqual(self.runs[g,engine,"forward"]["status"],
                             "TIMEOUT" if g=="08455b2e" else "OOM")

    def test_memory_controls(self):
        self.assertEqual(len(self.runs),len(self.probes["trials"]))
        for mode in ("none","lrat"):
            self.assertEqual(self.runs["08455b2e","cadical-"+mode,"solve"]["status"],"UNSAT_REPORTED")
            a=self.runs["5a72cb58","cadical-"+mode,"solve"]
            b=self.runs["5a72cb58","cadical-"+mode+"-20","solve"]
            self.assertEqual((a["limit"],a["status"]), (12_000_000_000, "OOM"))
            self.assertEqual((b["limit"],b["status"]), (20_000_000_000, "TIMEOUT"))
            self.assertGreater(b["rss"],a["limit"])
        self.assertEqual(self.runs["5a72cb58","cadical-drat","solve"]["status"],"OOM")
        self.assertEqual(self.runs["08455b2e","cadical-lrat","default"]["status"],"VERIFIED")
        original, = [r for (h,e),r in self.old.items() if h.startswith("08455b2e") and e=="cadical"]
        self.assertEqual(original["sha256"], self.runs["08455b2e","cadical-lrat","solve"]["sha256"])

    def test_coverage(self):
        for key, item in self.probes["production"].items():
            self.assertEqual(sum(item["widths"].values()),item["clauses"])
            self.assertEqual(sum(int(k)*v for k,v in item["widths"].items()),item["literals"])
            self.assertEqual((item["eo_rows"],item["eo_vars"]),(0,0) if key=="1d42a7c3" else (200,600))
