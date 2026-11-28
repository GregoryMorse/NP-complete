"""Native Boolean-family oracles, local fibers and all construction directions."""

import itertools as it
import random
import unittest
from np.model import CNF
from np.families.boolean import TripleFormula, CircuitSAT, TRIPLE_KINDS
from np.families.boolean_gadgets import exact_one_or, exact_one_or_values, nae_or
from np.transforms.boolean import (
    sat_to_exact_one,
    exact_one_positive,
    triple_to_cnf,
    triple_inclusion,
    sat_to_nae,
    nae_positive,
    sat_to_circuit,
    circuit_to_cnf,
)
from np.lab import models, count, oracle_models
from np.verify import audit_witnesses
from np.routing import compose_reductions


class BooleanFamilyTests(unittest.TestCase):
    def audit(self, reduction):
        return audit_witnesses(
            reduction, oracle_models(reduction.source), models(reduction.target)
        )

    def test_exact_one_and_nae_or_gadgets_all_local_extensions(self):
        for a, b in it.product((False, True), repeat=2):
            exact = []
            for aux in it.product((False, True), repeat=4):
                values = (a, b) + aux
                if all(
                    sum(values[abs(x) - 1] == (x > 0) for x in c) == 1
                    for c in exact_one_or(1, 2, 3, 4, 5, 6)
                ):
                    exact.append(aux)
            self.assertEqual(exact, [exact_one_or_values(a, b)])
            for reference in (False, True):
                matches = []
                for z in (False, True):
                    values = (a, b, z, reference)
                    if all(
                        0 < sum(values[abs(x) - 1] == (x > 0) for x in c) < 3
                        for c in nae_or(1, 2, 3, 4)
                    ):
                        matches.append(z)
                self.assertEqual(matches, [(a or b) if not reference else a and b])

    def test_native_triple_support_tables_all_raw_single_clauses(self):
        for n in range(4):
            literals = tuple(range(1, n + 1)) + tuple(range(-n, 0))
            for kind in TRIPLE_KINDS:
                for clause in it.product(literals, repeat=3):
                    if "positive-" in kind and any(x < 0 for x in clause):
                        continue
                    if "positive-" in kind and "nae-" in kind and len(set(clause)) != 3:
                        continue
                    p = TripleFormula(n, (clause,), kind)
                    expected = set(oracle_models(p))
                    actual = list(models(p))
                    self.assertEqual(set(actual), expected)
                    self.assertEqual(len(actual), len(set(actual)))
                    self.assertEqual(count(p), len(expected))
                    for three in (False, True):
                        self.audit(triple_to_cnf(p, width_three=three))
                    if kind == "1-in-3sat":
                        self.audit(exact_one_positive(p))
                    if kind in ("nae-3sat", "normalized-nae-3sat"):
                        self.audit(nae_positive(p))
        rng = random.Random(899)
        for _ in range(100):
            n = rng.randrange(1, 7)
            clauses = tuple(
                tuple(rng.choice((-1, 1)) * rng.randrange(1, n + 1) for j in range(3))
                for c in range(rng.randrange(12))
            )
            for kind in ("1-in-3sat", "nae-3sat", "normalized-nae-3sat"):
                p = TripleFormula(n, clauses, kind)
                self.assertEqual(set(models(p)), set(oracle_models(p)))
                self.assertEqual(count(p), len(list(oracle_models(p))))

    def test_all_522_small_cnf_clause_subsets_into_exact_one_nae_and_circuit(self):
        for n in range(3):
            clauses = tuple(
                tuple(s * (i + 1) for i, s in enumerate(signs) if s)
                for signs in it.product((0, 1, -1), repeat=n)
            )
            for mask in range(1 << len(clauses)):
                p = CNF(n, tuple(c for j, c in enumerate(clauses) if mask & (1 << j)))
                self.audit(sat_to_exact_one(p))
                self.audit(sat_to_circuit(p))
                for normalized in (False, True):
                    self.audit(sat_to_nae(p, normalized=normalized))
        full = tuple(it.product((-1, 1), (-2, 2), (-3, 3)))
        for mask in range(256):
            p = CNF(3, tuple(c for j, c in enumerate(full) if mask & (1 << j)))
            self.audit(sat_to_exact_one(p))
            self.audit(sat_to_nae(p))
            self.audit(sat_to_nae(p, normalized=False))
        for p in (
            CNF(0, ()),
            CNF(0, ((),)),
            CNF(4, ()),
            CNF(2, ((1, 1, -1), (2, 2))),
            CNF(5, ((1, 2, 3, 4, 5),)),
        ):
            self.audit(sat_to_exact_one(p))
            self.audit(sat_to_circuit(p))
            self.audit(sat_to_nae(p))

    def test_positive_nae_unique_anchor_and_no_hidden_phase_factor(self):
        anchors = tuple(c for c in it.combinations(range(1, 6), 3) if c != (3, 4, 5))
        p = TripleFormula(5, anchors, "positive-nae-3sat")
        self.assertEqual(
            set(oracle_models(p)),
            {(False, False, True, True, True), (True, True, False, False, False)},
        )
        self.audit(triple_to_cnf(p))
        from np.families.boolean import zero_certificate

        complete = tuple(it.combinations(range(1, 6), 3))
        full = TripleFormula(5, complete, "positive-nae-3sat")
        self.assertEqual(zero_certificate(full), "complete-five-vertex-hypergraph")
        self.audit(triple_to_cnf(full))
        for missing in complete:
            near = TripleFormula(
                5, tuple(c for c in complete if c != missing), "positive-nae-3sat"
            )
            self.assertIsNone(zero_certificate(near))
            self.assertEqual(count(near), 2)
            self.audit(triple_to_cnf(near))
        cases = [
            TripleFormula(0, (), "nae-3sat"),
            TripleFormula(5, (), "nae-3sat"),
            TripleFormula(3, ((1, 1, 2), (-1, 2, 3)), "nae-3sat"),
            TripleFormula(3, ((1, -1, 2),), "nae-3sat"),
            TripleFormula(1, ((1, 1, 1),), "nae-3sat"),
        ]
        for p in cases:
            self.audit(nae_positive(p))
            q = TripleFormula(p.nvars, p.clauses, "normalized-nae-3sat")
            self.audit(nae_positive(q))
        for kind, target in (
            ("positive-1-in-3sat", "1-in-3sat"),
            ("positive-nae-3sat", "nae-3sat"),
            ("normalized-positive-nae-3sat", "normalized-nae-3sat"),
        ):
            self.audit(
                triple_inclusion(TripleFormula(3, ((1, 2, 3),), kind), target_id=target)
            )

    def test_circuit_all_gate_truths_unused_nodes_and_seeded_dags(self):
        cases = [
            CircuitSAT(0, (), False),
            CircuitSAT(0, (), True),
            CircuitSAT(3, (), True),
            CircuitSAT(1, (("not", (0,)),), 1),
            CircuitSAT(2, (("xor", (0, 1)),), 2),
            CircuitSAT(0, (("and", ()),), 0),
            CircuitSAT(0, (("or", ()),), 0),
            CircuitSAT(3, (("xor", (0, 0)), ("and", (0, 1, 2)), ("not", (1,))), True),
        ]
        rng = random.Random(89934)
        for _ in range(150):
            n = rng.randrange(5)
            gates = []
            for i in range(rng.randrange(8)):
                available = n + i
                ops = (
                    ("false", "true", "and", "or")
                    if not available
                    else ("false", "true", "not", "and", "or", "xor")
                )
                op = rng.choice(ops)
                arity = (
                    0
                    if op in ("false", "true")
                    else 1
                    if op == "not"
                    else 2
                    if op == "xor"
                    else rng.randrange(5)
                    if available
                    else 0
                )
                gates.append(
                    (op, tuple(rng.randrange(available) for j in range(arity)))
                )
            output = (
                rng.choice((False, True))
                if not n + len(gates)
                else rng.choice([False, True] + list(range(n + len(gates))))
            )
            cases.append(CircuitSAT(n, tuple(gates), output))
        for p in cases:
            expected = set(oracle_models(p))
            self.assertEqual(set(models(p)), expected)
            self.assertEqual(count(p), len(expected))
            for three in (False, True):
                self.audit(circuit_to_cnf(p, width_three=three))
        self.assertEqual(count(CircuitSAT(100, (), True)), 1 << 100)
        self.assertEqual(count(TripleFormula(100, (), "1-in-3sat")), 1 << 100)
        self.assertEqual(count(TripleFormula(100, (), "normalized-nae-3sat")), 1 << 99)

    def test_signed_and_positive_compositions_on_same_source(self):
        p = CNF(3, ((1, -2, 3), (-1, 2)))
        a = sat_to_exact_one(p)
        b = exact_one_positive(a.target)
        self.audit(compose_reductions((a, b)))
        for normalized in (False, True):
            a = sat_to_nae(p, normalized=normalized)
            b = nae_positive(a.target)
            self.audit(compose_reductions((a, b)))
        a = sat_to_circuit(p)
        b = circuit_to_cnf(a.target, width_three=True)
        self.audit(compose_reductions((a, b)))

    def test_malformed_variants_literals_topology_and_pins_are_rejected(self):
        for args in ((1, ((1, 0, 1),)), (1, ((1, 1),)), (1, ((2, 2, 2),)), (True, ())):
            with self.assertRaises(ValueError):
                TripleFormula(*args)
        with self.assertRaises(ValueError):
            TripleFormula(2, ((1, 1, 2),), "positive-nae-3sat")
        with self.assertRaises(ValueError):
            TripleFormula(3, ((1, -2, 3),), "positive-1-in-3sat")
        for args in (
            (0, (("not", (0,)),), 0),
            (1, (("xor", (0,)),), 1),
            (1, (), 2),
            (1, (("and", (True,)),), 1),
        ):
            with self.assertRaises(ValueError):
                CircuitSAT(*args)


if __name__ == "__main__":
    unittest.main()
