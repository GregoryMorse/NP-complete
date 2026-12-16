"""Cross-check Atlas decisions, complete witnesses and certificates against independent oracles."""
from io import StringIO
from itertools import product
import json
from pathlib import Path
from random import Random
import subprocess
import tempfile
import unittest

from np.competitive_sat import solve as python_solve, verify_drat, write_dimacs
from np.model import CNF
from np.native_sat.bench import executable, run, summary, verify_model
from np.native_sat.build import EXE, WORK
from np.preprocessing.affine import equations, propose, recover
from np.preprocessing.parity_graph import check_refutation, solve as graph_solve
from np.testing.solver_cases import assignment, disguise, noisy_parities
from np.tests.test_competitive_sat import rup


def dimacs(p):
    stream = StringIO()
    write_dimacs(stream, p)
    return stream.getvalue().encode("ascii")


def brute(p):
    return any(p.accepts(bits) for bits in product((False, True), repeat=p.nvars))


CUBE = tuple(tuple(sign * i for i, sign in enumerate(signs, 1))
             for signs in product((-1, 1), repeat=3))
SOLVER = executable("atlas")
CHECKER = WORK / ("drat-trim" + EXE)


class PrototypeTests(unittest.TestCase):
    def test_signed_parity_is_implied(self):
        for mask in range(256):
            rows = tuple(c for i, c in enumerate(CUBE) if mask >> i & 1)
            p = CNF(3, rows + rows + ((1, 1, -1),))
            recovered = set(equations(p))
            allowed = [sum(bits) % 2 for bits in product((False, True), repeat=3) if p.accepts(bits)]
            self.assertEqual(recovered, {((1, 2, 3), bit) for bit in (0, 1) if 1-bit not in allowed})
        self.assertEqual(set(equations(CNF(2, ((1,), (-1, 2), (-2, 1))))),
                         {((1,), 1), ((1, 2), 0)})

    def test_parity_components(self):
        def encoding(support, rhs):
            return [tuple(-i if b else i for i, b in zip(support, bits))
                    for bits in product((0, 1), repeat=len(support)) if sum(bits) % 2 != rhs]

        # A tetrahedron, then the open graph obtained by dropping one vertex.
        supports = [(1, 2, 3), (1, 4, 5), (2, 4, 6), (3, 5, 6)]
        for size in (3, 4):
            for seed, rhs in enumerate(product((0, 1), repeat=size)):
                rows = [c for xs, bit in zip(supports, rhs) for c in encoding(xs, bit)]
                p = disguise(CNF(7, rows), seed)
                answer = graph_solve(p)
                self.assertEqual(answer.model is not None, brute(p))
                if answer.model is not None:
                    self.assertTrue(p.accepts(answer.model))
                    self.assertFalse(answer.refutation)
                else:
                    proof = answer.refutation
                    self.assertTrue(check_refutation(p, proof))
                    self.assertFalse(check_refutation(p, proof[1:]))
                    self.assertFalse(check_refutation(CNF(7, p.clauses[:-1]), proof))
                    self.assertFalse(check_refutation(p, proof + proof))
        for bad in ((), (((1, 1), 1),), (((0,), 1),), (((1,), 2),), (((1,), 1),)):
            self.assertFalse(check_refutation(CNF(1, ((1,),)), bad))
        self.assertEqual(graph_solve(CNF(0, ())).model, ())
        # Residual clauses can invalidate a candidate even on an empty graph.
        miss = graph_solve(CNF(0, ((),)))
        self.assertIsNone(miss.model)
        self.assertFalse(miss.refutation)

    def test_proposal_and_miss(self):
        p = noisy_parities(16, 3, 7401)
        sources, _, soft = recover(p)
        self.assertEqual(len(sources), 16)
        self.assertGreaterEqual(len(soft), 32)
        self.assertIsNone(propose(p, trials=0))
        model = propose(p, seed=7401)
        self.assertIsNotNone(model)
        self.assertTrue(p.accepts(model))
        self.assertIsNone(propose(CNF(p.nvars, p.clauses + ((),)), seed=7401, trials=8))
        self.assertIsNone(propose(CNF(3, CUBE)))
        self.assertIsNone(propose(CNF(0, ())))

    def test_model_checker(self):
        data = b"c original\np cnf 3 2\n1\n-2 0 2 0\n"
        verify_model(data, ["v 1 2", "v -3 0"])
        for bad in ["1 2 0", "1 2 3", "1 2 3 0 1", "1 2 2 3 0",
                    "1 2 -2 3 0", "1 2 4 0", "-1 2 3 0", "1 -2 3 0"]:
            with self.assertRaises(ValueError):
                verify_model(data, ["v " + bad])
        with self.assertRaises(ValueError):
            verify_model(b"p cnf 0 1\n0\n", ["v 0"])

    def test_reports(self):
        for name, count in (("satlib", 192), ("main2025", 12), ("robustness", 76)):
            path = Path(__file__).parents[1] / "results" / f"atlas-sat-{name}.json"
            report = json.loads(path.read_bytes())
            self.assertEqual(len(report["records"]), count)
            self.assertEqual(summary(report["records"]), report["summary"])
            for case in report["records"]:
                self.assertEqual(len(case["sha256"]), 64)
                self.assertIn("atlas", case["runs"])
                answers = set()
                for r in case["runs"].values():
                    if r["status"] in ("UNKNOWN", "TIMEOUT"):
                        self.assertNotIn("check_seconds", r)
                        self.assertEqual(r["par2"], 2 * report["timeout"])
                    else:
                        self.assertIn("check_seconds", r)
                        self.assertEqual(r["par2"], r["seconds"])
                        self.assertEqual("proof_bytes" in r, r["status"] == "UNSATISFIABLE")
                        answers.add(r["status"])
                self.assertLessEqual(len(answers), 1)


@unittest.skipUnless(SOLVER.is_file() and CHECKER.is_file(), "build with python -m np.native_sat.build --fetch")
class NativeTests(unittest.TestCase):
    def checked(self, p, expected, engine="atlas", seed=0):
        with tempfile.TemporaryDirectory(dir=WORK) as tmp:
            src, proof = Path(tmp)/"test.cnf", Path(tmp)/"test.drat"
            data = dimacs(p)
            src.write_bytes(data)
            r = run(engine, src, data, proof, timeout=10, seed=seed)
            self.assertEqual(r["status"], "SATISFIABLE" if expected else "UNSATISFIABLE")
            self.assertIn("check_seconds", r)
            return r["stats"], proof.read_bytes() if proof.is_file() else b""

    def test_boundaries(self):
        for p in (CNF(0, ()), CNF(0, ((),)), CNF(2, ((1,), (-1,))),
                  CNF(1, ((1, 1), (-1, 1))), CNF(5, ((-5, -5), (1, -1), (2,))),
                  CNF(3, CUBE), CNF(3, CUBE[:-1]), CNF(2, ((2,), (), ()))):
            with self.subTest(p=p):
                self.checked(p, brute(p))
        self.checked(CNF(137, ((-136,),)), True)

    def test_every_cube_subset_and_random_formulas(self):
        rng = Random(180)
        for mask in range(256):
            p = CNF(3, tuple(c for i, c in enumerate(CUBE) if mask >> i & 1))
            self.checked(p, brute(p))
        for _ in range(48):
            n = rng.randint(1, 6)
            p = CNF(n, tuple(tuple(rng.choice((-1, 1))*rng.randint(1, n)
                                   for _ in range(rng.randint(1, 5)))
                             for _ in range(rng.randint(0, 24))))
            self.checked(p, brute(p))

    def test_hall_signed_and_sparse(self):
        for domains in ([range(3)]*4, [range(4), range(3), range(1, 4), (0, 2, 3), range(4), range(5, 9)]):
            for seed in range(3):
                p = disguise(assignment(domains), seed)
                stats, proof = self.checked(p, False)
                self.assertEqual(stats["path"], "hall")
                self.assertEqual(stats["proof_steps"], len(proof.splitlines()))
                if len(domains) == 4:
                    self.assertEqual(stats["proof_steps"], 13)
                rows = list(p.clauses)
                for line in proof.splitlines():
                    *clause, zero = map(int, line.split())
                    self.assertEqual(zero, 0)
                    self.assertTrue(rup(rows, clause))
                    rows.append(tuple(clause))
                self.assertEqual(rows[-1], ())

    def test_missing_edge_and_disabled_paths(self):
        p = assignment([range(3)]*4, exact=True)
        changed = CNF(p.nvars, tuple(c for c in p.clauses if c != (-1, -4)))
        self.assertTrue(brute(changed))
        self.checked(disguise(changed, 7), True)
        stats, _ = self.checked(p, False, "no-hall")
        self.assertEqual(stats["path"], "cdcl")
        self.assertGreater(stats["guided"], 0)
        stats, _ = self.checked(p, False, "plain")
        self.assertEqual(stats["groups"], 0)
        q = assignment([range(4)]*4, exact=True)
        self.checked(q, True)
        stats, _ = self.checked(q, True, "no-guide")
        self.assertEqual(stats["guided"], 0)
        self.checked(assignment([(), range(3)]), False)

    def test_affine_and_fallback(self):
        p = noisy_parities(16, 3, 7401)
        stats, _ = self.checked(p, True, seed=7401)
        self.assertEqual(stats["path"], "affine")
        self.assertEqual(stats["inputs"], 16)
        stats, _ = self.checked(p, True, "no-affine")
        self.assertEqual(stats["path"], "cdcl")
        stats, _ = self.checked(CNF(p.nvars, p.clauses + ((),)), False)
        self.assertEqual(stats["path"], "cdcl")
        self.assertGreater(stats["hypotheses"], 0)

    def test_python_frontend_with_same_reference(self):
        backend = executable("cadical")
        p = assignment([range(3)]*4)
        with tempfile.TemporaryDirectory(dir=WORK) as tmp:
            src, proof = Path(tmp)/"original.cnf", Path(tmp)/"proof.drat"
            src.write_bytes(dimacs(p))
            r = python_solve(p, cadical=backend, matching=True, proof_path=proof, timeout=10)
            self.assertEqual(r.status, "UNSATISFIABLE")
            verify_drat(CHECKER, src, proof, timeout=10)
        r = python_solve(CNF(3, CUBE[:-1]), cadical=backend, gaussian=True, timeout=10)
        self.assertEqual(r.status, "SATISFIABLE")

    def test_cli_and_invalid_proof(self):
        for data in (b"", b"0", b"p cnf -1 0", b"p cnf 1 0\np cnf 1 0",
                     b"p cnf 1 1\n1", b"p cnf 1 1\n-2 0", b"p cnf 1 1\n-2147483648 0",
                     b"p cnf 0 0\n0", b"p cnf 1 2\n1 0", b"p x 2 0"):
            r = subprocess.run([SOLVER, "-"], capture_output=True, input=data, timeout=5)
            self.assertEqual(r.returncode, 1)
            self.assertNotIn(b"s ", r.stdout)
        data = b"c hello\np cnf 2 2\n1\n-2 0 2 0\n%\n0\n"
        r = subprocess.run([SOLVER, "-"], capture_output=True, input=data, timeout=5)
        self.assertEqual(r.returncode, 10)
        verify_model(data, r.stdout.decode().splitlines())
        with tempfile.TemporaryDirectory(dir=WORK) as tmp:
            src, proof = Path(tmp)/"p.cnf", Path(tmp)/"existing.drat"
            src.write_bytes(b"p cnf 2 1\n1 2 0\n")
            proof.write_bytes(b"0\n")
            r = subprocess.run([SOLVER, src, proof], capture_output=True, timeout=5)
            self.assertEqual(r.returncode, 1)
            self.assertEqual(proof.read_bytes(), b"0\n")
            with self.assertRaises(RuntimeError):
                verify_drat(CHECKER, src, proof, timeout=5)


if __name__ == "__main__":
    unittest.main()
