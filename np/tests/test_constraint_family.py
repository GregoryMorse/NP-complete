"""Independent complete witness sets and unique auxiliary fibers."""

from itertools import product, combinations
import random
import unittest

from np.model import CNF
from np.families.linear import PseudoBoolean
from np.families.quadratic import QUBO
from np.families.csp import FiniteCSP, engine_view
from np.families.table_engine import _residual
from np.lab import models, count, oracle_models
from np.transforms.constraints import (
    sat_to_pb,
    pb_to_ilp,
    ilp_to_pb,
    sat_to_qubo,
    qubo_to_ilp,
    sat_to_csp,
    csp_to_binary,
    binary_to_csp,
    csp_to_cnf,
)
from np.verify import audit_witnesses


class ConstraintFamilyTests(unittest.TestCase):
    def audit(self, r):
        return audit_witnesses(r, oracle_models(r.source), models(r.target))

    def agree(self, p):
        expected = set(oracle_models(p))
        actual = list(models(p))
        self.assertEqual(len(actual), len(set(actual)))
        self.assertEqual(set(actual), expected)
        self.assertEqual(count(p), len(expected))

    def test_all_signed_small_pseudo_boolean_rows_and_relations(self):
        for n in range(3):
            for row in product(range(-2, 3), repeat=n):
                for op in ("<=", ">=", "="):
                    for bound in range(-4, 5):
                        p = PseudoBoolean(n, (row,), (op,), (bound,), 3, 4)
                        self.agree(p)
                        r = pb_to_ilp(p)
                        self.audit(r)
                        self.audit(ilp_to_pb(r.target))
        # Negating the smallest signed value must grow the destination width.
        p = PseudoBoolean(1, ((-128,),), (">=",), (-128,), 8, 8)
        r = pb_to_ilp(p)
        self.assertEqual((r.target.coefficient_bits, r.target.rhs_bits), (9, 9))
        self.assertEqual(count(PseudoBoolean(100, (), (), (), 1, 1)), 1 << 100)

    def test_all_small_quadratic_coefficients_thresholds_and_product_fibers(self):
        for n in range(4):
            pairs = tuple(combinations(range(n), 2))
            for coefficients in product((-1, 0, 1), repeat=n + len(pairs)):
                linear = coefficients[:n]
                quadratic = tuple(
                    (i, j, a) for (i, j), a in zip(pairs, coefficients[n:]) if a
                )
                for bound in range(-2, 3):
                    p = QUBO(n, linear, quadratic, 0, bound, 2, 1, 3)
                    self.agree(p)
                    self.audit(qubo_to_ilp(p))
        p = QUBO(100, (0,) * 100, (), 0, 0, 1, 1, 1)
        self.assertEqual(count(p), 1 << 100)
        p = QUBO(2, (1, 0), ((0, 0, 2), (1, 0, 3), (0, 1, -3)), -4, 0, 4, 4, 1)
        self.assertEqual((p.linear, p.quadratic), ((3, 0), ()))
        self.agree(p)

    def test_all_522_small_cnfs_and_raw_gate_penalties(self):
        cases = []
        for n in range(3):
            clauses = tuple(
                tuple(
                    i + 1 if b else -i - 1
                    for i, b in enumerate(pattern)
                    if b is not None
                )
                for pattern in product((None, False, True), repeat=n)
            )
            for mask in range(1 << len(clauses)):
                cases.append(
                    CNF(n, tuple(c for j, c in enumerate(clauses) if mask >> j & 1))
                )
        self.assertEqual(len(cases), 522)
        cases += [
            CNF(2, (c,))
            for width in range(5)
            for c in product((1, -1, 2, -2), repeat=width)
        ]
        full = tuple(product((-1, 1), (-2, 2), (-3, 3)))
        cases += [
            CNF(3, tuple(c for j, c in enumerate(full) if mask >> j & 1))
            for mask in range(256)
        ]
        cases += [CNF(4, ()), CNF(4, ((),)), CNF(3, ((1, 2), (-1, 3), (-2, -3)))]
        for p in cases:
            for factory in (sat_to_pb, sat_to_qubo, sat_to_csp):
                r = factory(p)
                self.audit(r)
                self.agree(r.target)
                if factory == sat_to_qubo:
                    # Check all raw auxiliary assignments for one-clause short cases.
                    if p.nvars <= 2 and len(p.clauses) == 1:
                        audit_witnesses(r, oracle_models(p), oracle_models(r.target))
                        self.assertTrue(
                            all(
                                r.target.value(w) >= 0
                                for w in product((False, True), repeat=r.target.nvars)
                            )
                        )

    def test_explicit_tables_empty_domains_zero_arity_repeats_and_unused_labels(self):
        for kind in ("finite-csp", "binary-csp"):
            domains = ((0, 1), (2, 7))
            tuples = tuple(product(*domains))
            for mask in range(16):
                p = FiniteCSP(
                    domains,
                    (
                        (
                            (0, 1),
                            tuple(row for i, row in enumerate(tuples) if mask >> i & 1),
                        ),
                    ),
                    kind,
                )
                self.agree(p)
                for three in (False, True):
                    self.audit(csp_to_cnf(p, source_id=kind, width_three=three))
        cases = [
            FiniteCSP((), ()),
            FiniteCSP((), (((), ((),)),)),
            FiniteCSP((), (((), ()),)),
            FiniteCSP(((),), ()),
            FiniteCSP(((0, 1),), (((0, 0), ((0, 0), (1, 0), (1, 1), (1, 1))),)),
            FiniteCSP(((1 << 128,), (4, 9)), ()),
            FiniteCSP(((0, 1, 2, 3, 4),), (((0,), ((1,), (2,), (3,), (4,))),)),
        ]
        for p in cases:
            self.agree(p)
            self.audit(csp_to_binary(p))
            for three in (False, True):
                self.audit(csp_to_cnf(p, width_three=three))
        self.assertEqual(count(FiniteCSP(((0, 1),) * 100, ())), 1 << 100)
        self.assertIsNone(_residual((0,), ()))

    def test_hidden_variable_bijections_and_gac_domains_under_restrictions(self):
        rng = random.Random(35038)
        for _ in range(150):
            n = rng.randrange(1, 6)
            domains = tuple(tuple(range(rng.randrange(1, 4))) for _ in range(n))
            tables = []
            for _ in range(rng.randrange(5)):
                scope = tuple(rng.sample(range(n), rng.randrange(n + 1)))
                rows = tuple(
                    row
                    for row in product(*(domains[v] for v in scope))
                    if rng.randrange(2)
                )
                tables.append((scope, rows))
            p = FiniteCSP(domains, tuple(tables))
            self.agree(p)
            r = csp_to_binary(p)
            self.audit(r)
            self.audit(binary_to_csp(r.target))
            self.audit(csp_to_cnf(p))
            original_domains, original_tables = engine_view(p)
            hidden_domains, hidden_tables = engine_view(r.target)
            for v, domain in enumerate(domains):
                for j in range(len(domain)):
                    left = list(original_domains)
                    left[v] = 1 << j
                    right = list(hidden_domains)
                    right[v] = 1 << j
                    a = _residual(tuple(left), original_tables)
                    b = _residual(tuple(right), hidden_tables)
                    self.assertEqual(a is None, b is None)
                    if a is not None:
                        self.assertEqual(a[0], b[0][:n])

    def test_all_ternary_boolean_tables_transport_every_nonempty_domain_restriction(
        self,
    ):
        rows = tuple(product((0, 1), repeat=3))
        for mask in range(256):
            p = FiniteCSP(
                ((0, 1),) * 4,
                (
                    (
                        (0, 1, 2),
                        tuple(row for j, row in enumerate(rows) if mask >> j & 1),
                    ),
                ),
            )
            r = csp_to_binary(p)
            self.audit(r)
            ordinary, tables = engine_view(p)
            hidden, links = engine_view(r.target)
            for restrictions in product((1, 2, 3), repeat=3):
                left = restrictions + ordinary[3:]
                right = restrictions + hidden[3:]
                a = _residual(left, tables)
                b = _residual(right, links)
                self.assertEqual(a is None, b is None)
                if a is not None:
                    self.assertEqual(a[0], b[0][:4])

    def test_seeded_interacting_rows_and_quadratics_with_bit_boundaries(self):
        rng = random.Random(35036)
        for _ in range(100):
            n = rng.randrange(6)
            rows = tuple(
                tuple(rng.randrange(-4, 5) for _ in range(n))
                for _ in range(rng.randrange(5))
            )
            rhs = tuple(rng.randrange(-6, 7) for _ in rows)
            p = PseudoBoolean(
                n, rows, tuple(rng.choice(("<=", ">=", "=")) for _ in rows), rhs, 4, 4
            )
            self.agree(p)
            self.audit(pb_to_ilp(p))
            q = QUBO(
                n,
                tuple(rng.randrange(-4, 5) for _ in range(n)),
                tuple(
                    (i, j, rng.randrange(-4, 5)) for i, j in combinations(range(n), 2)
                ),
                rng.randrange(-10, 11),
                rng.randrange(-10, 11),
                4,
                5,
                5,
            )
            self.agree(q)
            self.audit(qubo_to_ilp(q))
        for bits in (1, 8, 64, 128):
            p = QUBO(1, (-(1 << (bits - 1)),), (), 0, 0, bits, 1, 1)
            self.agree(p)
            self.audit(qubo_to_ilp(p))

    def test_malformed_encodings_and_witness_type_separation(self):
        invalid = [
            lambda: PseudoBoolean(True, (), (), (), 1, 1),
            lambda: PseudoBoolean(1, ((1,),), ("<",), (0,), 2, 1),
            lambda: PseudoBoolean(1, ((2,),), ("=",), (0,), 2, 1),
            lambda: QUBO(1, (0,), ((0, 1, 1),), 0, 0, 2, 1, 1),
            lambda: QUBO(1, (1,), ((0, 0, 1),), 0, 0, 2, 1, 1),
            lambda: QUBO(1, (True,), (), 0, 0, 2, 1, 1),
            lambda: FiniteCSP(((False, 1),), ()),
            lambda: FiniteCSP(((0, "x"),), ()),
            lambda: FiniteCSP(((0,),), (((1,), ((0,),)),)),
            lambda: FiniteCSP(((0,),), (((0,), ((1,),)),)),
            lambda: FiniteCSP(((0,),) * 3, (((0, 1, 2), ((0, 0, 0),)),), "binary-csp"),
        ]
        for fn in invalid:
            with self.assertRaises(ValueError):
                fn()
        self.assertFalse(FiniteCSP(((0, 1),), ()).accepts((True,)))
        self.assertFalse(QUBO(1, (0,), (), 0, 0, 1, 1, 1).accepts((0,)))


if __name__ == "__main__":
    unittest.main()
