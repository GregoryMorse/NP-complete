"""Tiny signed CNFs, independently replayed and also checked by truth tables."""
from itertools import product
import json
import os
from pathlib import Path
from random import Random
import subprocess
import tempfile
import unittest

from np.research.neon.support_cdcl import check_prefix, handoff, steps

SUFFIX = ".exe" if os.name == "nt" else ""
BIN = Path("np/tmp/native-sat-v1")
SUPPORT = Path(os.environ.get("ATLAS_SUPPORT", "np/tmp/blind25/support"+SUFFIX)).resolve()
CHECK = BIN/("lrat-check"+SUFFIX)
UNIT = [(1, 2, 3), (4, 5, 6), (-1, -4), (-1, -5), (-1, -6)]


def satisfied(clause, mask):
    return any(bool(mask & 1 << (abs(x)-1)) == (x > 0) for x in clause)


@unittest.skipUnless(SUPPORT.is_file(), "build support.cpp or set ATLAS_SUPPORT")
class GeneralSupport(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.i = 0

    def solve(self, rows, depth=3, verify=True):
        self.i += 1
        self.src, self.out = (self.root/f"{self.i}.{ext}" for ext in ("cnf", "lrat"))
        n = max((abs(l) for c in rows for l in c), default=0)
        lines = ["c test", f"p cnf {n} {len(rows)}"]
        lines += [" ".join(map(str, (*row, 0))) for row in rows]
        self.src.write_text("\n".join(lines)+"\n")
        p = subprocess.run([SUPPORT, self.src, self.out, str(depth)], capture_output=True, timeout=8)
        self.assertIn(p.returncode, (0, 20), p.stderr)
        s = json.loads(p.stdout)
        self.assertEqual(p.returncode == 20, s["closed"])
        self.assertEqual(bool(s["steps"]), self.out.exists())
        self.lemmas = []
        if self.out.exists():
            meta = check_prefix(self.src, self.out)
            for k in ("steps", "closed", "units", "pairs"):
                self.assertEqual(meta[k], s[k])
            self.lemmas = [c for _, c, _ in steps(self.out, n, len(rows))]
        if verify:
            for mask in range(1 << n):
                if all(satisfied(c, mask) for c in rows):
                    self.assertFalse(s["closed"])
                    self.assertTrue(all(satisfied(c, mask) for c in self.lemmas))
        return s

    def test_relaxation_boundaries(self):
        for rows in ([], [()], [(1,), (-1,)], [(1, 1, 2), (-2, 2, 3)], [(1, 2, 3)]):
            self.assertFalse(self.solve(rows)["steps"])
        self.assertEqual(self.solve(UNIT, "scan")["calls"], 0)
        self.assertFalse(self.solve(UNIT+[(7,), (-7,)])["closed"])
        self.assertIn((-1,), self.lemmas)
        self.assertEqual(self.solve([(1, 2, 3), (1, 2, 4)])["groups"], 3)
        self.assertEqual(self.solve([(1, 2, 3), (-1, 2, 3)])["groups"], 3)
        wide = [tuple(range(2, 258)), (1, 258, 259), tuple(range(1, 258))]
        wide += [(-1, -j) for j in range(2, 258)]
        self.assertEqual(self.solve(wide, verify=False)["rows"], 2)
        self.assertIn((-1,), self.lemmas)
        # Different row memberships prevent compression across 64-bit words.
        wide.extend((v, 260+2*v, 261+2*v) for v in range(2, 258))
        self.assertTrue(self.solve(wide, 0, verify=False)["units"])
        self.assertIn((-1,), self.lemmas)

    def test_complements_and_cascade(self):
        rows = [(1, 2, 3), (-1, 4, -5), (-1, -4), (-1, 5)]
        self.assertEqual(self.solve(rows)["units"], 1)
        self.assertIn((-1,), self.lemmas)
        rows = UNIT + [(1, 7, 8), (-2, -7), (-2, -8)]
        self.assertGreaterEqual(self.solve(rows, 0)["rounds_changed"], 2)
        self.assertIn((-2,), self.lemmas)
        rows = [(1, 2, 3), (4, 5, 6), (7, 8, 9), (-1, -7), (-1, -8),
                (-4, -9), (-1, -5), (-1, -6)]
        self.assertEqual(self.solve(rows, 0)["steps"], 0)
        self.assertGreaterEqual(self.solve(rows, 1)["rounds_changed"], 2)
        self.assertTrue(any(set(c) == {-1, -4} for c in self.lemmas))
        self.assertIn((-1,), self.lemmas)

    def test_exhaustive_bipartite(self):
        # All 512 exclusion subsets. Only the complete cut can be UNSAT.
        cuts = list(product((1, -2, 3), (-4, 5, -6)))
        for mask in range(512):
            rows = [(1, -2, 3), (-4, 5, -6)]
            rows.extend((-x, -y) for i, (x, y) in enumerate(cuts) if mask >> i & 1)
            self.assertEqual(self.solve(rows)["closed"], mask == 511)
        self.assertEqual(self.lemmas[-1], ())
        self.assertEqual(set(self.lemmas[:-1]), {(-x,) for x in (1, -2, 3, -4, 5, -6)})

    def test_signed_random(self):
        rng = Random(9348)
        for _ in range(120):
            def row(k):
                return tuple(v*rng.choice((-1, 1)) for v in rng.sample(range(1, 8), k))
            rows = [row(rng.randint(3, 5)) for _ in range(6)]
            rows.extend(row(2) for _ in range(25))
            rng.shuffle(rows)
            self.solve(rows)

    def test_sparse_and_invalid(self):
        many = [tuple(range(i, i+3)) for i in range(7, 12310, 3)]
        s = self.solve(UNIT+many, verify=False)
        self.assertFalse(s["dense"])
        self.assertIn((-1,), self.lemmas)
        self.src.write_text("p cnf 1 1\n2 0\n")
        p = subprocess.run([SUPPORT, self.src, self.root/"bad.lrat"], capture_output=True)
        self.assertEqual(p.returncode, 1)
        self.assertFalse((self.root/"bad.lrat").exists())

    def test_damaged_and_reused_paths(self):
        self.solve(UNIT)
        self.out.write_text("6 -1 0 3 4 2 0\n")  # missing the exclusion of 6
        with self.assertRaises(ValueError):
            check_prefix(self.src, self.out)
        self.out.write_text("6 -1 0 6 2 0\n")
        with self.assertRaises(ValueError):
            check_prefix(self.src, self.out)
        p = subprocess.run([SUPPORT, self.src, self.out], capture_output=True)
        self.assertEqual(p.returncode, 1)
        self.assertEqual(self.out.read_text(), "6 -1 0 6 2 0\n")

    @unittest.skipUnless(CHECK.is_file(), "build native validation tools")
    def test_handoff(self):
        for atlas in (False, True):
            solver = BIN/(("atlas-sat" if atlas else "cadical")+SUFFIX)
            for extra, expected in (([], "SAT"), ([(7,), (-7,)], "UNSAT"),
                                    ([(1,)], "UNSAT")):
                self.solve(UNIT+extra)
                dst = self.root/f"full-{self.i}.lrat"
                info = handoff(self.src, self.out, solver, CHECK, dst, atlas=atlas)
                self.assertEqual(info["status"], expected)
                self.assertEqual(dst.is_file(), expected == "UNSAT")


class Census(unittest.TestCase):
    def test_frozen_records(self):
        from np.benchmarks.blind25.data import selection
        from np.native_sat.public import MANIFEST
        here = Path(__file__).parent
        records = json.loads((here/"support_census.json").read_bytes())["records"]
        old = json.loads(MANIFEST.read_bytes())["main2025"]+selection()["instances"]
        self.assertEqual([x["gbd"] for x in records], [x["gbd"] for x in old])
        self.assertEqual(len(records), 52)
        self.assertEqual(sum("prefix_replay" in x for x in records), 30)
        for row in records:
            s = row["search"]
            if s["closed"]:
                self.assertEqual(row["replay"]["exit"], 0)
                self.assertEqual(row["proof_sha256"],
                                 "46e7f7ea9b067bef03b15e8d30344495911de75856727f7b5dda10f64547a463")
            elif s["steps"]:
                for k in ("units", "pairs", "steps", "closed"):
                    self.assertEqual(s[k], row["prefix_replay"][k])
            else:
                self.assertNotIn("proof_sha256", row)
