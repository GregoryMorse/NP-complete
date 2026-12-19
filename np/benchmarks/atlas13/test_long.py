"""Verify the frozen protocol, archive attachment, and independent scoring."""
from collections import Counter
import hashlib
import unittest

from . import long_report as report
from . import long_run as run


class LongProtocol(unittest.TestCase):
    def test_release(self):
        freeze = report.read("long_freeze.json")
        self.assertEqual(run.sha(run.FREEZE), "d6ec34c96ac6de55029420fa1b6fa4e16daf2e10421581ab3b383f1445728bc2")
        self.assertEqual((freeze["release"], freeze["control"]), (run.RELEASE, run.CONTROL))
        self.assertEqual(freeze["arms"], run.ARMS)
        self.assertEqual((freeze["seconds"], freeze["check_seconds"], freeze["seed"],
                          freeze["target_lanes"], freeze["cap_bytes"]), (300, 600, 0, 10, 12_000_000_000))
        for name in ("long_run.py", "long_panel.py", "build_long.sh"):
            self.assertEqual(run.sha(run.HERE / name), freeze["sources"]["np/benchmarks/atlas13/" + name])
        previous = report.read("../atlas12/freeze.json")
        for key in ("cadical", "kissat-solver", "ae-solver", "lrat-check", "drat-trim"):
            self.assertEqual(freeze["binaries"][key], previous["binaries"][key])
        self.assertEqual(freeze["previous"]["atlas-front"], report.read("../atlas12/automatic.json")["binary"])
        self.assertEqual(freeze["previous"]["atlas-rewrite"], previous["binaries"]["atlas-rewrite"])
        self.assertEqual(freeze["binaries"]["atlas-front"], report.read("retired.json")["front"])
        self.assertEqual(freeze["binaries"]["atlas-rewrite"], report.read("pair_audit.json")["rewrite"])

    def test_locked_cases(self):
        rows = []
        locks = ["facca18fbe71c4d25fcd089034bb967e8b52b12fcadb495280944d3ac8560194","0da4e5c2a16767dc2c8a032c7a16b3bb584e46c5ea78de26bf04558a6aac356a"]
        for shard, digest in enumerate(locks):
            name = f"long_inputs{shard}.json"
            self.assertEqual(run.sha(run.HERE / name), digest)
            lock = report.read(name)
            self.assertEqual(lock["freeze"], run.sha(run.FREEZE))
            self.assertEqual(lock["plan"], run.PLAN_HASH)
            for record, planned in zip(lock["instances"], run.plan()[shard::2], strict=True):
                self.assertEqual(planned, {k: record[k] for k in planned})
                self.assertGreater(record["bytes"], record["xz_bytes"])
                g = record["gbd"]
                self.assertEqual(run.order(g), sorted(run.ARMS, key=lambda a:
                                 hashlib.sha256(f"atlas13-long-v1/{g}/{a}".encode()).hexdigest()))
                rows.append(record)
        self.assertEqual(len(rows), 115)
        for key in ("sha256", "xz_sha256", "gbd", "isohash"):
            self.assertEqual(len({r[key] for r in rows}), 115)
        self.assertEqual(Counter(r["result"] for r in rows), {"sat": 60, "unsat": 55})
        self.assertEqual(len({r["family"] for r in rows}), 16)

    def test_cutoffs_and_pairing(self):
        def row(status, time, family="one"):
            return dict(status=status, seconds=time, family=family)

        a = [row("SAT", 60), row("UNSAT", 300), row("TIMEOUT", 300, "two")]
        b = [row("CHECK_TIMEOUT", 1), row("UNSAT", 59), row("SAT", 100, "two")]
        by = {(i, arm): r for arm, rows in (("x", a), ("y", b)) for i,r in enumerate(rows)}
        self.assertEqual(report.summary(by, "x", 300),
                         dict(total=2, sat=1, unsat=1, par2=960, macro=390))
        self.assertEqual(report.summary(by, "x", 60),
                         dict(total=1, sat=1, unsat=0, par2=300, macro=105))
        self.assertEqual(report.paired(by, "x", "y"), ([a[0]], [b[2]], 1, 0, -201))
        self.assertEqual(report.paired(by, "x", "y", 60), ([a[0]], [b[1]], 0, 1, -1))
        self.assertEqual(report.paired(by, "x", "y", family="two"), ([], [b[2]], 0, 0, -500))
        for status in ("OOM", "CHECK_ERROR", "ERROR", "CHECK_OOM", "UNKNOWN", "CHECK_TIMEOUT"):
            self.assertEqual(report.score(row(status, 1), 300), 600)


class LongResults(unittest.TestCase):
    def test_complete_pairs(self):
        by = report.archive()
        self.assertEqual(len(by), 805)
        for cutoff in (60, 300):
            totals = {}
            for arm in run.ARMS:
                rows = [by[c["gbd"], arm] for c in run.plan()]
                ok = [r for r in rows if r["status"] in ("SAT", "UNSAT") and r["seconds"] <= cutoff]
                stats = report.summary(by, arm, cutoff)
                self.assertEqual(stats["total"], len(ok))
                self.assertAlmostEqual(stats["par2"], sum(r["seconds"] for r in ok) +
                                       (115-len(ok)) * 2 * cutoff)
                totals[arm] = stats
            for arm, ref in report.PAIRS + report.FALLBACKS:
                wins, losses, both, neither, saved = report.paired(by, arm, ref, cutoff)
                self.assertEqual(len(wins)+len(losses)+both+neither, 115)
                self.assertEqual(len(wins)+both, totals[arm]["total"])
                self.assertEqual(len(losses)+both, totals[ref]["total"])
                self.assertAlmostEqual(saved, totals[ref]["par2"]-totals[arm]["par2"])

    def test_attribution(self):
        by = report.archive()
        self.assertEqual(Counter(r["status"] for r in by.values()), dict(
            SAT=308, UNSAT=67, TIMEOUT=316, OOM=62, CHECK_TIMEOUT=51, CHECK_OOM=1))
        self.assertEqual({r["family"] for r in by.values() if r["status"].startswith("CHECK")},
                         {"hashtable-safety"})
        current, previous = report.CURRENT, report.PREVIOUS
        wins, losses, both, neither, delta = report.paired(by, current, previous)
        self.assertEqual((len(wins), losses, both, neither), (1, [], 58, 56))
        self.assertEqual(round(delta, 2), 264.33)
        g = wins[0]["gbd"]
        self.assertEqual(g[:8], "12b4a08e")
        for arm in (current, previous):
            self.assertEqual(by[g, arm]["stage"], "skip")
        for c in run.plan():
            a, b = [by[c["gbd"], e] for e in (current, previous)]
            if report.solved(a) and report.solved(b):
                self.assertEqual(a["sha256"], b["sha256"])
            self.assertEqual(report.solved(a, 60), report.solved(b, 60))
        all_misses = [c for c in run.plan() if not any(report.solved(by[c["gbd"], e]) for e in run.ARMS)]
        self.assertEqual(Counter(c["result"] for c in all_misses), {"unsat": 41, "sat": 10})
        interval = [r for r in by.values() if r["family"] == "interval-matching"]
        self.assertEqual(Counter(r["status"] for r in interval), {"TIMEOUT": 140})
        for arm in run.ARMS[4:]:
            self.assertEqual(sum(r.get("stage") == "applied" and r["engine"] == arm
                                 for r in interval), 19)
        stock, atlas = [{c["gbd"] for c in run.plan()
                         if any(report.solved(by[c["gbd"], e]) for e in pool)}
                        for pool in (run.ARMS[:3], run.ARMS[4:])]
        self.assertEqual((len(stock), len(atlas)), (63, 64))
        self.assertEqual({g[:8] for g in atlas-stock}, {"a64f3c1a"})

    def test_published_tables(self):
        by = report.archive()
        self.assertEqual(report.render(by), (run.HERE/"RESULTS.md").read_text(encoding="utf-8"))
        self.assertEqual(report.dashboard(by), (run.HERE/"compare.html").read_text(encoding="utf-8"))
