"""Verify the frozen protocol, controls and archive, including negative cases."""
from collections import Counter
from copy import deepcopy
from io import BytesIO
from pathlib import Path
import tempfile
import unittest

from . import audit as a
from . import report as r
from .strict import clauses, check


class StrictTests(unittest.TestCase):
    def test_dimacs(self):
        with tempfile.TemporaryDirectory() as d:
            src = Path(d)/"input.cnf"
            src.write_bytes(b"c split rows\np cnf 3 2\n-1 2\n-3 0 3 0\n")
            self.assertEqual(list(clauses(src, dict(n=3, m=2))), [(-1, 2, -3), (3,)])
            src.write_bytes(b"p cnf 3 2\n-1 2 0 4 0\n")
            with self.assertRaises(ValueError):
                list(clauses(src, dict(n=3, m=2)))

    def test_deleted_premises(self):
        rows = [(1,), (-1,), (2, 3), (4,)]
        trace = b"5 5 0 0\n6 -5 0 -5 1 2 0\n6 d 3 6 0\n7 0 1 2 0\n"
        self.assertEqual(check(rows, 4, BytesIO(trace)),
                         dict(rup=1, rat=1, pure=1, deleted=2, retained=3))
        for bad in (trace.replace(b"d 3", b"d 1"), trace.replace(b"d 3", b"d 6"),
                    trace.replace(b"d 3", b"d 8"), trace.replace(b"-5 1 2", b"-5 1"),
                    trace.replace(b"7 0 1 2 0", b"7 0 0"), trace[:-10], trace+b"8 1 0 0\n"):
            with self.assertRaises(ValueError):
                check(rows, 4, BytesIO(bad))

    def test_missing_rats(self):
        # Original 3 has no cited ID. Discarding it as irrelevant would accept
        # an invalid pure pivot. Its deletion first makes the step legitimate.
        rows = [(1,), (-1,), (-3, 4)]
        missing = b"4 3 0 0\n5 0 1 2 0\n"
        with self.assertRaises(ValueError):
            check(rows, 3, BytesIO(missing))
        self.assertEqual(check(rows, 3, BytesIO(b"3 d 3 0\n"+missing))["pure"], 1)
        with self.assertRaises(ValueError):
            check([(1,), (-1,)], 2, BytesIO(b"3 4 0 0\n4 -4 0 0\n5 0 1 2 0\n"))

    def test_tautological_partner(self):
        trace = b"3 -3 1 0 0\n4 3 -1 0 -3 0\n5 0 1 2 0\n"
        self.assertEqual(check([(1,), (-1,)], 2, BytesIO(trace))["rat"], 1)
        with self.assertRaises(ValueError):
            check([(1,), (-1,)], 2, BytesIO(trace.replace(b"-3 0\n", b"-3 1 0\n")))


class DesignTests(unittest.TestCase):
    def test_protocol(self):
        cases, plan = a.audit_inputs()
        self.assertEqual(len(cases), 54)
        self.assertEqual(len({c["family"] for c in cases[:32]}), 19)
        self.assertEqual(sum(c["result"] == "sat" for c in cases[:32]), 19)
        self.assertEqual(sum(c["result"] == "unsat" for c in cases[32:]), 19)
        self.assertEqual([plan[k] for k in ("front_ms", "binary_ms", "support_ms", "transport_ms")],
                         [100, 600, 6000, 3000])

    def test_window_denominators(self):
        def trial(engine, extend, arm):
            return dict(arm=arm, engine=engine, status="UNSAT", index=0, stages=[
                dict(engine="front", stats={"support_extension": 1} if extend else {})])
        by = {(arm, 0): trial(engine, grant, arm) for arm, engine, grant in (
            ("30-cadical", "cadical", True), ("30-kissat", "front", True),
            ("30-ae", "ae", False), (a.OFF, "none", False))}
        by[a.OFF, 0]["status"] = "UNKNOWN"
        g = r.grants(by, [0], "support")
        self.assertEqual((len(g["false"]), len(g["given"]), g["observed"]), (1, 2, 3))
        self.assertEqual((g["any_false"], g["never"], g["off_missed"]), ({0}, set(), {0}))
        for arm in (a.OFF, "27-cadical"):
            with self.assertRaises(ValueError):
                a.extension(trial("front", True, arm))
        with self.assertRaises(ValueError):
            a.extension(dict(stages=[dict(engine="front",
                             stats={"binary_extension": 1, "support_extension": 1})]))


class ArchiveTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases, cls.plan, cls.by = a.checked()

    def test_receipts(self):
        receipts = a.read("receipts")
        self.assertEqual(set(receipts), {"freeze.json", "cutoff.json", "census0.json", "census1.json",
                         *(f"{name}{s}.json"
                         for s in (0, 1) for name in ("inputs", "measurements", "replay"))})
        for path, digest in receipts.items():
            self.assertEqual(a.digest(a.HERE/path), digest)
        a.audit_replay(self.cases, self.plan, self.by)

    def test_audit_and_report(self):
        self.assertEqual(len(self.by), 540)
        report = r.score(self.cases, self.plan, self.by)
        self.assertEqual(report, (a.HERE/"RESULTS.md").read_text(encoding="utf-8"))
        self.assertEqual(len(a.ARMS), 9)
        self.assertNotIn(a.OFF, a.ARMS)
        for t in self.by.values():
            if t["arm"] == a.OFF:
                self.assertIn(a.extension(t), (None, "planning"))
                self.assertFalse(any(s["engine"] != "front" for s in t["stages"]))

    def test_scored_outcomes(self):
        rows = [t for (arm, _), t in self.by.items() if arm != a.OFF]
        self.assertEqual(Counter(t["status"] for t in rows),
                         dict(SAT=95, UNSAT=66, OOM=9, TIMEOUT=316))
        for ids, expected in zip(self.plan["shards"],
                                 [[(9,11), (10,12), (10,11)], [(2,9), (4,10), (2,9)]],
                                 strict=True):
            for engine, counts in zip(a.ENGINES, expected, strict=True):
                base, old, new = [{i for i in ids if a.won(self.by[v+engine, i])}
                                  for v in ("", "27-", "30-")]
                self.assertEqual(old, new)
                self.assertTrue(base <= new)
                self.assertEqual((len(base), len(new)), counts)

    def test_post_score_census(self):
        probes = set()
        for shard, ids in enumerate(self.plan["shards"]):
            census = a.read(f"census{shard}")
            self.assertEqual(census["measurements"], a.digest(a.HERE/f"measurements{shard}.json"))
            probes.add(census["probe"])
            for i, record in zip(ids, census["records"], strict=True):
                c = self.cases[i]
                self.assertEqual(record["gbd"], c["gbd"])
                if i >= 32 or c["family"] == "graph-isomorphism":
                    self.assertEqual(sum(record["widths"].values()), c["m"])
                for t in r.screens(self.by, [i]):
                    marker = a.extension(t)
                    self.assertEqual(record["marker"], marker+"-ready" if marker else None)
                    if record["marker"]:
                        self.assertEqual(a.front(t)["status"], "UNKNOWN")
                        self.assertTrue(record["support"]["exhausted"])
                        self.assertFalse(record["support"]["closed"])
        self.assertEqual(len(probes), 1)
        ids = range(len(self.cases))
        for name, count in (("binary", 0), ("support", 12)):
            g = r.grants(self.by, ids, name)
            self.assertEqual((g["observed"], len(g["given"]), len(g["false"]),
                              len(g["never"])), (162, count, count, count//3))

    def test_attribution(self):
        additions = Counter()
        for j in (0, 1):
            for item in a.read(f"replay{j}")["records"]:
                new, old = item["30"], item["27"]
                if new["status"] == "SAT":
                    self.assertEqual(new["assignment_le"], old["assignment_le"])
                else:
                    self.assertEqual(old["duplicate_of"], "30")
                    additions.update(new["strict"])
        self.assertEqual([additions[k] for k in ("pure", "rat", "rup", "deleted")],
                         [24809, 49425, 79190, 98809])
        for i in range(len(self.cases)):
            for t in r.screens(self.by, [i]) + r.screens(self.by, [i], "27"):
                self.assertEqual(a.hit(t), a.hit(self.by[a.OFF, i]))
        run = a.read("cutoff")
        self.assertEqual(run["measurements"], a.digest(a.HERE/"measurements0.json"))
        self.assertEqual((run["seconds"], run["concurrent"]), (90, True))
        self.assertEqual([t["arm"] for t in run["trials"]], ["kissat", "27-kissat", "30-kissat"])
        for t in run["trials"]:
            self.assertEqual(t["gbd"], self.cases[15]["gbd"])
            self.assertEqual((t["engine"], t["status"], t["certificate"]), ("kissat", "SAT", "model"))
            self.assertLess(t["seconds"], 60)

    def test_tampering(self):
        records = list(self.by.values())
        for corrupt in (records[:-1], [*records, records[0]]):
            with self.assertRaises(ValueError):
                a.validate(self.cases, self.plan, corrupt)
        i = next(i for i, t in enumerate(records) if t["status"] == "UNSAT")
        for key, bad in (("engine", "other"), ("certificate", "model"), ("seconds", 60.1),
                         ("proof_sha256", "invalid"), ("trace_bytes", 0), ("check_seconds", -1),
                         ("status", "SAT"), ("cpu", 0), ("gbd", "wrong")):
            corrupt = list(records)
            corrupt[i] = dict(records[i], **{key:bad})
            with self.assertRaises(ValueError):
                a.validate(self.cases, self.plan, corrupt)
        corrupt = deepcopy(records)
        corrupt[i]["stages"][-1]["proof_mode"] = "other"
        with self.assertRaises(ValueError):
            a.validate(self.cases, self.plan, corrupt)
