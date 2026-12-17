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

    def test_unary_and_priority(self):
        for mode in ("units", "priority"):
            s = self.solve(UNIT+[(1, 7, 8), (-2, -7), (-2, -8)], mode)
            self.assertEqual((s["calls"], s["units"], s["pairs"]), (0, 2, 0))
        padded = [(7, 8, 9)]*65536 + UNIT
        self.assertEqual(self.solve(padded, "units", False)["units"], 0)
        self.assertEqual(self.solve(padded, "priority", False)["units"], 1)
        self.assertEqual(self.solve(UNIT, "auto")["scans"], 0)
        self.assertFalse(self.solve([(1, 2, 3)]*600, "gate")["passed"])
        sparse = self.solve(UNIT+[(-1, -4)]*600, "auto")
        self.assertTrue(sparse["passed"])
        self.assertEqual((sparse["calls"], sparse["steps"]), (0, 0))

    def test_signed_parity_projection(self):
        # The third choice of each short row has no support. The remaining
        # six binary domains index two independently signed truth tables.
        rng = Random(134)
        for rhs in (0, 1):
            small = [(3*i+1, 3*i+2, 3*i+3) for i in range(6)]
            wide = [tuple(range(19, 51)), tuple(range(51, 83))]
            rows = small+wide+[(-x, -c) for _, _, c in small for x in wide[0]]
            for r, sign in zip(wide, (0, rhs)):
                bits = [x for x in range(64) if x.bit_count()%2 == sign]
                for x, b in zip(r, bits):
                    rows.extend((-x, -v[1-(b >> j & 1)]) for j, v in enumerate(small))
            rows += [rows[-1]]*5500
            signs = [rng.choice((-1, 1)) for _ in range(83)]
            rows = [tuple(l*signs[abs(l)] for l in row) for row in rows]
            rng.shuffle(rows)
            s = self.solve(rows, "auto", False)
            self.assertTrue(s["passed"])
            self.assertEqual(s["residual"]["bits"], 6)
            self.assertEqual(s["residual"]["tables"], 2)
            self.assertEqual(s["closed"], bool(rhs))
            if rhs and CHECK.exists():
                run = subprocess.run([CHECK, self.src, self.out], capture_output=True, timeout=5)
                self.assertIn(b"c VERIFIED", run.stdout.splitlines())
            if not rhs:
                true = {v[0] for v in small} | {w[0] for w in wide}
                model = sum(1 << (x-1) for x in range(1, 83) if (x in true) == (signs[x] > 0))
                self.assertTrue(all(satisfied(c, model) for c in rows+self.lemmas))

    def test_sparse_promotion_after_conditional_loss(self):
        # Hypothesis 1 forces 4 and 7, which conflict. Dropping 1 then
        # eliminates 254 alternatives in each padded domain.
        rows = [(1, 2, 3), (4, 5, 6), (7, 8, 9), (-4, -7)]
        rows += [(-1, -x) for x in (5, 6, 8, 9)]
        for i in range(50):
            choices = tuple(range(10+i*256, 266+i*256))
            rows.append(choices)
            rows.extend((-x, -y) for x in choices[2:] for y in (2, 3))
        s = self.solve(rows, "lift", False)
        self.assertFalse(s["closed"])
        self.assertFalse(s["residual"]["unary"]["dense"])
        self.assertTrue(s["residual"]["compacted"]["dense"])
        self.assertIn((-1,), self.lemmas)
        self.assertEqual(s["units"], 12701)

    @unittest.skipUnless(CHECK.is_file() and (SUPPORT.parent/("support-reduce"+SUFFIX)).is_file(),
                         "build the residual writer and checker")
    def test_streamed_handoff(self):
        from np.research.neon.support_residual import trial
        reduce = SUPPORT.parent/("support-reduce"+SUFFIX)
        # The learned unit -1 drops clauses, shortens clauses, and has to
        # be restored if the residual solver picks a different value.
        for extra, expected in (([(1, 7), (-1, 8)], "SAT"),
                                ([(1,)], "UNSAT"),
                                ([(1, 7), (-7, 8), (-8,)], "UNSAT"),
                                ([(1, 9), (7, 8), (7, -8), (-7, 8), (-7, -8)], "UNSAT")):
            s = self.solve(UNIT+extra, "units")
            self.assertEqual(s["units"], 1)
            work = self.root/str(self.i)
            work.mkdir()
            info = trial(self.src, self.out, reduce, BIN/("cadical"+SUFFIX), CHECK, work)
            self.assertEqual(info["status"], expected)
            self.assertGreater(info["shortened"], 0)
            self.assertGreaterEqual(info["satisfied"], 3)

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

    def test_crafted_certificate(self):
        import hashlib
        import lzma
        from collections import Counter
        here = Path(__file__).parent
        study = json.loads((here/"support_study.json").read_bytes())["records"]
        gi = next(x for x in study if x["gbd"].startswith("6ff70"))
        auto = gi["auto"]
        r = auto["residual"]
        self.assertEqual((r["unary"]["active"], r["compacted"]["active"]), (35400, 10480))
        self.assertEqual(r["compacted"]["widths"], {"2": 120, "32": 320})
        eq = r["projection"]
        self.assertEqual(len(eq), 10)
        self.assertEqual(sum(row["rhs"] for row in eq) % 2, 1)
        self.assertEqual(Counter(Counter(x for row in eq for x in row["literals"]).values()), {2: 30})
        path = here/"crafted_original.lrat.xz"
        with lzma.open(path) as f:
            self.assertEqual(hashlib.file_digest(f, "sha256").hexdigest(), auto["proof_sha256"])
        with lzma.open(path) as f:
            count = 0
            width = 0
            for count, line in enumerate(f, 1):
                fields = line.split()
                k = fields.index(b"0") - 1
                width = max(width, k)
                self.assertEqual(int(fields[0]), auto["clauses"]+count)
                self.assertLessEqual(max((abs(int(w)) for w in fields[1:k+1]), default=0), auto["vars"])
                self.assertFalse(any(w.startswith(b"-") for w in fields[k+2:]))
            self.assertEqual((count, width, k), (105997, 14, 0))

    def test_routing(self):
        here = Path(__file__).parent
        routes = json.loads((here/"support_routing.json").read_bytes())["records"]
        self.assertEqual(len(routes), 52)
        self.assertEqual(sum(r["previous"] for r in routes), 4)
        self.assertEqual([r["gbd"][:8] for r in routes if r["search"]["passed"]],
                         ["0ed8c064", "6ff70a3a"])
        for row in routes:
            if row["search"]["passed"]:
                self.assertEqual(len(row["repeats"]), 2)
                for record in [row["search"], *row["repeats"]]:
                    self.assertTrue(record["closed"])
                    self.assertEqual(record["replay"]["exit"], 0)
                    self.assertEqual(record["proof_sha256"], row["search"]["proof_sha256"])
            else:
                self.assertEqual(row["search"]["scans"], 0)

    def test_matching_requires_cliques(self):
        from np.research.neon.support_hall_residual import inspect
        rows = [[1, 2], [3, 4], [5, 6, 7]]
        adj = {x: [y for y in col if x != y] for col in ((1, 3, 5), (2, 4, 6), (7,)) for x in col}
        report = inspect(rows, adj)
        self.assertEqual(report["rounds"][0]["matching"]["choices"], 5)
        adj[1].remove(5)
        adj[5].remove(1)
        with self.assertRaisesRegex(ValueError, "unverified exclusion clique"):
            inspect(rows, adj)
        here = Path(__file__).parent
        saved = json.loads((here/"support_hall_residual.json").read_bytes())
        self.assertTrue(saved["matches_certificate"])
        self.assertEqual([r["propagated"]["choices"] for r in saved["rounds"]], [26584, 10480, 10480])
