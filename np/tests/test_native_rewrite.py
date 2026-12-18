"""Independent prefix checks, truth tables, malformed controls and CDCL replay."""
from itertools import combinations, product
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from np.native_sat.bench import checker, verify_lrat
from np.native_sat.rewrite import run
from np.native_sat.route import BINARIES
from np.tests.test_native_frontend import encode


def models(n, rows):
    for bits in product((False, True), repeat=n):
        if all(any(bits[abs(l)-1] == (l > 0) for l in c) for c in rows):
            yield bits


def replay(test, original, path):
    """Check all hints in the emitted LRAT subset, including unused SAT prefixes."""
    db = {i: set(c) for i, c in enumerate(original, 1)}
    last = len(db)

    def rup(clause, hints):
        if any(-l in clause for l in clause):
            test.assertEqual(hints, [])
            return
        false = set(clause)
        for i, hint in enumerate(hints):
            test.assertGreater(hint, 0)
            rem = db[hint] - false
            if not rem:
                test.assertEqual(i, len(hints)-1)
                return
            test.assertEqual(len(rem), 1)
            u = rem.pop()
            test.assertNotIn(-u, false)
            false.add(-u)
        test.fail("missing conflict")

    for line in (path/"prefix").read_text().splitlines():
        ident, second, *rest = line.split()
        test.assertEqual(rest.pop(), "0")
        if second == "d":
            test.assertEqual(int(ident), last)
            for i in rest:
                del db[int(i)]
            continue
        last += 1
        test.assertEqual(int(ident), last)
        parts = list(map(int, [second, *rest]))
        sep = parts.index(0)
        clause, hints = set(parts[:sep]), parts[sep+1:]
        if hints and hints[0] > 0:
            rup(clause, hints)
        else:
            pivot = int(second)
            against = sorted(k for k, c in db.items() if -pivot in c)
            for k in against:
                test.assertEqual(hints.pop(0), -k)
                seq = []
                while hints and hints[0] > 0:
                    seq.append(hints.pop(0))
                rup((clause-{pivot}) | (db[k]-{-pivot}), seq)
            test.assertEqual(hints, [])
        db[last] = clause
    m, high, *ids = map(int, (path/"ids").read_text().split())
    test.assertEqual((m, high, ids), (len(db), last, sorted(db)))
    lines = (path/"rewrite.cnf").read_text().splitlines()
    test.assertEqual(int(lines[0].split()[3]), m)
    retained = [set(map(int, line.split()[:-1])) for line in lines[1:]]
    test.assertEqual(retained, [db[i] for i in ids])
    return retained


def pigeon(n):
    rows = [[1+i*n+j for j in range(n)] for i in range(n+1)]
    return rows+[[-a[j], -b[j]] for a, b in combinations(rows, 2) for j in range(n)]


@unittest.skipUnless(run.BINARY.is_file(), "build np.native_sat.rewrite.build first")
class Rewriting(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.src = self.root/"input"
        self.i = 0

    def next_path(self):
        self.i += 1
        return self.root/str(self.i)

    def rewrite(self, n, rows, mode, *, skip=False):
        self.src.write_bytes(encode(n, rows))
        path = self.next_path()
        subprocess.run([run.BINARY, mode, "lrat", self.src, path], check=True)
        if skip:
            self.assertFalse((path/"stats").exists())
            return
        info, mapping = run.metadata(path)
        retained = replay(self, rows, path)
        lines = [line.split() for line in (path/"prefix").read_text().splitlines()]
        adds = [r for r in lines if r[1] != "d"]
        hints = sum(len(r)-r.index("0")-2 for r in adds)
        self.assertEqual(len(adds), info["additions"])
        if mode == "sym":
            h = sum(abs(l) in mapping for r in rows for l in r)
            self.assertEqual(hints, 8+4*len(mapping)+2*h+3*info["touched"])
        else:
            self.assertEqual(hints, 2*info["touched"])
        return info, mapping, retained

    def test_exactly_one_is_not_count_preserving(self):
        rows = [[1, 2], [-1, -2]]
        info, mapping, result = self.rewrite(2, rows, "sym")
        self.assertEqual(info["additions"], 17)
        self.assertEqual(info["variables"], 5)
        self.assertEqual(info["clauses"], 3)
        self.assertEqual(len(list(models(2, rows))), 2)
        decoded = [tuple(bits[mapping[i]-1] for i in (1, 2)) for bits in models(5, result)]
        self.assertEqual(decoded, [(False, True)]*8)  # two dead inputs and selector

    def test_all_binary_sign_sets(self):
        pairs = [(a, b) for a in (1, -1) for b in (2, -2)]
        for mask in range(1, 16):
            rows = [c for i, c in enumerate(pairs) if mask & (1 << i)]
            symmetric = bool(mask & 2) == bool(mask & 4)
            r = self.rewrite(2, rows, "sym", skip=not symmetric)
            if symmetric:
                info, mapping, clauses = r
                projected = {tuple(bits[mapping[i]-1] for i in (1, 2))
                             for bits in models(info["variables"], clauses)}
                self.assertEqual(projected, {v for v in models(2, rows) if not v[0] or v[1]})

    def test_multi_swap_with_fixed_literals(self):
        rows = [[1, 2], [-1, 3, 5], [-2, 4, 5], [-3, -4], [-5, 6]]
        info, mapping, clauses = self.rewrite(6, rows, "sym")
        self.assertEqual(set(mapping), {1, 2, 3, 4})
        self.assertEqual(info["touched"], 4)
        self.assertEqual(info["additions"], 5+4*4+2*4)
        self.assertEqual({tuple(v[mapping.get(i, i)-1] for i in range(1, 7))
                          for v in models(info["variables"], clauses)},
                         {v for v in models(6, rows) if not v[0] or v[1]})

    def test_signed_matching_rows(self):
        for signs in product((1, -1), repeat=3):
            first, second = [1, 2, 3], [s*v for s, v in zip(signs, [4, 5, 6])]
            rows = [first, second]+[[-x, -y] for x, y in zip(first, second)]
            info, mapping, clauses = self.rewrite(6, rows, "sym")
            self.assertEqual(info["variables"], 13)
            self.assertEqual(info["additions"], 39)
            self.assertEqual(set(mapping), set(range(1, 7)))
            projected = {tuple(v[mapping[i]-1] for i in range(1, 7))
                         for v in models(13, clauses)}
            expected = {v for v in models(6, rows)
                        if not v[3] or v[0] == (signs[0] > 0)}
            self.assertEqual(projected, expected)

    def test_signed_rectangles_with_disjunctions(self):
        for seed in range(8):
            rows = [[i, j, 6] for i in (-1, 2) for j in (-3, 4, 5)]
            if seed & 1:
                rows.reverse()
            rows = [[-l if (seed & 2 and l == 2) or (seed & 4 and l == 6) else l
                     for l in r] for r in rows]
            for mode in ("bva", "sbva"):
                info, mapping, clauses = self.rewrite(6, rows, mode)
                self.assertFalse(mapping)
                self.assertEqual((info["moves"], info["additions"], info["clauses"]), (1, 5, 5))
                projected = [v[:6] for v in models(7, clauses)]
                self.assertEqual(set(projected), set(models(6, rows)))
                self.assertEqual(set(map(projected.count, projected)), {1, 2})

    def test_no_gain_or_malformed(self):
        for rows in ([], [[]], [[1]], [[1, 1]], [[1, -1]], [[1, 2], [2, 1]],
                     [[1, 3], [1, 4], [2, 3], [2, 4]], [[1, 3], [1, 4], [2, 3], [2, 5]]):
            self.rewrite(5, rows, "sbva", skip=True)
        self.src.write_bytes(b"p cnf 1 1\n2 0\n")
        proc = subprocess.run([run.BINARY, "sym", "lrat", self.src, self.next_path()], capture_output=True)
        self.assertNotEqual(proc.returncode, 0)

    def test_structural_tie_changes_first_rectangle(self):
        rows = [[1, j] for j in range(4, 10)] + [[2, j] for j in range(4, 7)]
        rows += [[3, j] for j in range(7, 10)] + [[1, 10], [10, 11], [11, 3]]
        for mode, picked in (("bva", 2), ("sbva", 3)):
            info, _, clauses = self.rewrite(11, rows, mode)
            self.assertIn({-12, picked}, clauses)
            self.assertEqual(bool(info["ties"]), mode == "sbva")

    def test_rebase_preserves_signs_and_deletions(self):
        path = self.next_path()
        (path/"backend").mkdir(parents=True)
        (path/"ids").write_text("3 15\n1\n4\n13\n")
        suffix = "3 d 1 0\n4 101 -12 0 -2 3 0\n5 0 2 4 0\n"
        (path/"backend"/"proof").write_text(suffix)
        subprocess.run([run.BINARY, "join", path], check=True)
        self.assertEqual((path/"prefix").read_text(), "15 d 1 0\n16 101 -12 0 -4 13 0\n17 0 4 16 0\n")

    def test_backends(self):
        for backend in ("cadical", "kissat"):
            if not BINARIES[backend].exists() or not checker(backend == "cadical").exists():
                self.skipTest("build pinned backend and checker")
            rows = [[i, j] for i in (1, 2, 3) for j in (4, 5, 6)]
            for mode in ("sym", "bva", "sbva"):
                for n, cnf, status in [(20, pigeon(4), "UNSAT"),
                                       (20, [[-l if abs(l) in (1, 6, 8) else l for l in c]
                                             for c in pigeon(4)], "UNSAT"),
                                       (6, rows, "SAT"),
                                       (6, rows+[[-1, -2], [-4, -5]], "UNSAT")]:
                    self.src.write_bytes(encode(n, cnf))
                    dest = self.next_path()
                    r = run.solve(self.src, dest, mode, backend, cap_ms=2000)
                    self.assertEqual((r["stage"], r["status"]), ("applied", status))
                    if backend == "cadical" and status == "UNSAT":
                        proof = dest/"proof"
                        proof.write_bytes(proof.read_bytes().strip().rsplit(b"\n", 1)[0]+b"\n")
                        with self.assertRaises(ValueError):
                            verify_lrat(self.src, proof, timeout=5)

    def test_unchecked_certificate_is_never_published(self):
        if not BINARIES["cadical"].exists():
            self.skipTest("build CaDiCaL first")
        self.src.write_bytes(encode(12, pigeon(3)))
        dest = self.next_path()
        with patch.object(run, "verify_lrat", side_effect=subprocess.TimeoutExpired("check", 1)):
            row = run.solve(self.src, dest, "sym", "cadical", cap_ms=2000)
        self.assertEqual(row["status"], "CHECK_TIMEOUT")
        self.assertNotIn("certificate", row)
        self.assertFalse((dest/"proof").exists())

    def test_expired_rewrite_is_isolated(self):
        self.src.write_bytes(encode(2, [[1, 2], [-1, -2]]))
        if not BINARIES["cadical"].exists():
            self.skipTest("build CaDiCaL first")
        r = run.solve(self.src, self.next_path(), "sym", "cadical", cap_ms=0.00001)
        self.assertEqual((r["stage"], r["status"]), ("cap", "SAT"))
