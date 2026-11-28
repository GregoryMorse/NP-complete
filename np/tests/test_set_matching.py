"""Full small native counts, inverse maps, parameter vectors and donor kernels."""

from itertools import combinations, product
from math import comb, factorial
from random import Random
import unittest

from np.classic import ExactCover, VertexSubset
from np.graphs import Graph
from np.model import CNF
from np.families.set_matching import (
    SetPacking,
    ExactThreeCover,
    ThreeMatching,
    PerfectThreeMatching,
    matching_oracle,
    conflict_masks,
)
from np.families.independent_sets import cardinality_polynomial
from np.families.boolean import TripleFormula
from np.transforms.set_matching import (
    packing_to_independent,
    independent_to_packing,
    x3c_to_exact,
    x3c_to_cnf,
    perfect_matching_to_x3c,
    perfect_to_matching,
    matching_to_packing,
    x3c_to_packing,
    set_relation_to_ilp,
    exact_one_to_perfect_matching,
)
from np.transforms.boolean import sat_to_exact_one, exact_one_positive
from np.lab import models, count, solve, oracle_models
from np.verify import audit_witnesses


def subsets(values):
    values = tuple(values)
    for mask in range(1 << len(values)):
        yield tuple(v for i, v in enumerate(values) if mask & (1 << i))


def small_cnfs():
    for n in range(3):
        clauses = tuple(
            tuple((i + 1) * sign for i, sign in enumerate(signs) if sign)
            for signs in product((-1, 0, 1), repeat=n)
        )
        for rows in subsets(clauses):
            yield CNF(n, rows)


class SetMatchingTests(unittest.TestCase):
    def audit(self, r):
        return audit_witnesses(r, oracle_models(r.source), models(r.target))

    def native(self, p):
        expected = set(oracle_models(p))
        actual = set(models(p))
        self.assertEqual(actual, expected, p)
        self.assertEqual(count(p), len(expected), p)
        self.assertEqual(solve(p) is not None, bool(expected), p)
        return expected

    def test_x3c_binary_universe_omission(self):
        u=(1<<512)-1
        p=ExactThreeCover(u,((0,1,u-1),))
        for three in (False,True):
            for encoding in ('auto','direct','counter'):
                r=x3c_to_cnf(p,width_three=three,encoding=encoding)
                self.assertEqual(r.target,CNF(0,((),)))
                self.audit(r)

    def test_all_indexed_packings_empty_equal_rows_and_thresholds(self):
        total = 0
        for u in range(3):
            choices = tuple(subsets(range(u)))
            for t in range(5):
                for rows in product(choices, repeat=t):
                    polynomial = [0] * (t + 1)
                    for w in product((False, True), repeat=t):
                        if SetPacking(u, rows, 0).accepts(w):
                            polynomial[sum(w)] += 1
                    actual = cardinality_polynomial(conflict_masks(rows))
                    self.assertEqual(tuple(polynomial[: len(actual)]), actual)
                    self.assertFalse(any(polynomial[len(actual) :]))
                    for k in range(-1, t + 2):
                        p = SetPacking(u, rows, k)
                        self.native(p)
                        self.audit(packing_to_independent(p))
                        self.audit(set_relation_to_ilp(p, source_id=p.kind))
                        total += 1
        self.assertEqual(total, 2491)

    def test_incidence_bridge_all_small_graphs_and_isolated_vertices(self):
        total = 0
        for n in range(5):
            for edges in subsets(combinations(range(n), 2)):
                for k in range(-1, n + 2):
                    p = VertexSubset(Graph(n, edges, False), k, "independent-set")
                    first = independent_to_packing(p)
                    self.audit(first)
                    self.assertEqual(count(p), count(first.target))
                    self.audit(packing_to_independent(first.target))
                    self.assertEqual(packing_to_independent(first.target).target, p)
                    total += 1
        self.assertEqual(total, 513)

    def test_x3c_all_small_distinct_systems_and_every_direct_encoding(self):
        total = 0
        for u in (0, 3, 6):
            rows = tuple(combinations(range(u), 3))
            for t in range(min(3, len(rows)) + 1):
                for chosen in combinations(rows, t):
                    p = ExactThreeCover(u, chosen)
                    self.native(p)
                    for r in (
                        x3c_to_exact(p),
                        x3c_to_packing(p),
                        set_relation_to_ilp(p, source_id=p.kind),
                    ):
                        self.audit(r)
                    for three, encoding in product(
                        (False, True), ("auto", "direct", "counter")
                    ):
                        self.audit(x3c_to_cnf(p, width_three=three, encoding=encoding))
                    total += 1
        self.assertEqual(total, 1354)

    def test_threshold_matching_all_small_rectangular_parts_and_bounds(self):
        total = 0
        for sizes in product(range(3), repeat=3):
            universe = tuple(product(*(range(n) for n in sizes)))
            for rows in subsets(universe):
                for k in range(-1, min(sizes) + 2):
                    p = ThreeMatching(sizes, rows, k)
                    expected = self.native(p)
                    self.assertEqual(set(matching_oracle(p)), expected)
                    self.audit(matching_to_packing(p, source_id=p.kind))
                    self.audit(set_relation_to_ilp(p, source_id=p.kind))
                    total += 1
        self.assertEqual(total, 1585)

    def test_perfect_matching_all_small_triple_sets_and_four_bridges(self):
        total = 0
        for q in range(3):
            for rows in subsets(product(range(q), repeat=3)):
                p = PerfectThreeMatching(q, rows)
                expected = self.native(p)
                self.assertEqual(set(matching_oracle(p)), expected)
                for r in (
                    perfect_matching_to_x3c(p),
                    perfect_to_matching(p),
                    matching_to_packing(p, source_id=p.kind),
                    set_relation_to_ilp(p, source_id=p.kind),
                ):
                    self.audit(r)
                total += 1
        self.assertEqual(total, 259)

    def test_signed_exact_one_full_fibers_repeated_literals_and_unused_bits(self):
        cases = []
        for n in range(4):
            cases.append(TripleFormula(n, ()))
            literals = tuple(range(1, n + 1)) + tuple(range(-n, 0))
            cases.extend(
                TripleFormula(n, (row,)) for row in product(literals, repeat=3)
            )
        rows = tuple(product((1, -1, 2, -2), repeat=3))
        cases.extend(TripleFormula(2, pair) for pair in product(rows, repeat=2))
        rng = Random(79)
        for _ in range(100):
            cases.append(
                TripleFormula(
                    3,
                    tuple(
                        tuple(rng.choice((1, -1, 2, -2, 3, -3)) for _ in range(3))
                        for _ in range(3)
                    ),
                )
            )
        independent = 0
        for p in cases:
            r = exact_one_to_perfect_matching(p, source_id=p.kind)
            self.audit(r)
            self.assertEqual(count(p), count(r.target))
            if len(r.target.triples) <= 13:
                actual = set(models(r.target))
                brute = {
                    w
                    for w in product((False, True), repeat=len(r.target.triples))
                    if r.target.accepts(w)
                }
                self.assertEqual(actual, brute)
                independent += 1
        self.assertEqual((len(cases), independent), (4488, 268))

    def test_sat_and_positive_exact_one_compositions_on_full_small_cnf_family(self):
        for p in small_cnfs():
            signed = sat_to_exact_one(p).target
            positive = exact_one_positive(signed).target
            expected = len(tuple(oracle_models(p)))
            for original in (signed, positive):
                r = exact_one_to_perfect_matching(original, source_id=original.kind)
                self.assertEqual(count(r.target), expected)
                for w in models(r.target):
                    self.assertTrue(original.accepts(r.decode(w)))
                    self.assertEqual(r.encode(r.decode(w)), w)

    def test_complete_three_literal_clause_family_and_bit_payload_boundaries(self):
        clauses = tuple(product((1, -1), (2, -2), (3, -3)))
        for rows in subsets(clauses):
            p = CNF(3, rows)
            source = sat_to_exact_one(p).target
            target = exact_one_to_perfect_matching(source, source_id=source.kind).target
            self.assertEqual(count(target), len(tuple(oracle_models(p))))
        p = SetPacking(2, ((0,), (), (1,)), 1 << 127)
        self.assertEqual(count(p), 0)
        self.audit(set_relation_to_ilp(p, source_id=p.kind))
        self.assertEqual(
            set_relation_to_ilp(p, source_id=p.kind).target.parameters["b_rhs"], 1
        )

    def test_column_frequency_crossings_all_exact_one_encoding_forms(self):
        containing_zero = tuple((0,) + pair for pair in combinations(range(1, 6), 2))
        for h in (4, 7, 8, 10):
            rows = tuple(
                row
                for subset in containing_zero[:h]
                for row in (subset, tuple(v for v in range(6) if v not in subset))
            )
            p = ExactThreeCover(6, rows)
            expected = tuple(oracle_models(p))
            self.assertEqual(len(expected), h)
            for three, encoding in product(
                (False, True), ("auto", "direct", "counter")
            ):
                r = x3c_to_cnf(p, width_three=three, encoding=encoding)
                audit_witnesses(r, expected, models(r.target))

    def test_large_independent_components_dense_matching_and_deep_forcing(self):
        p = SetPacking(0, ((),) * 100, 0)
        self.assertEqual(count(p), 1 << 100)
        self.assertEqual(
            count(SetPacking(0, p.sets, 50)), sum(comb(100, j) for j in range(50, 101))
        )
        self.assertEqual(solve(p), (False,) * 100)
        source = TripleFormula(100, ())
        target = exact_one_to_perfect_matching(source, source_id=source.kind).target
        self.assertEqual(count(target), 1 << 100)
        self.assertTrue(target.accepts(solve(target)))
        for q in (3, 4, 6):
            p = PerfectThreeMatching(q, tuple(product(range(q), repeat=3)))
            self.assertEqual(count(p), factorial(q) ** 2)
            general = perfect_to_matching(p).target
            self.assertEqual(count(general), factorial(q) ** 2)
            self.assertEqual(
                count(matching_to_packing(general, source_id=general.kind).target),
                factorial(q) ** 2,
            )
            if q <= 4:
                self.assertEqual(len(tuple(oracle_models(p))), factorial(q) ** 2)
        self.assertEqual(count(ExactCover(2000, tuple((i,) for i in range(2000)))), 1)
        self.assertTrue(
            ExactCover(2000, tuple((i,) for i in range(2000))).accepts(
                solve(ExactCover(2000, tuple((i,) for i in range(2000))))
            )
        )
        with self.assertRaises(ValueError):
            tuple(
                oracle_models(
                    PerfectThreeMatching(7, tuple(product(range(7), repeat=3)))
                )
            )

    def test_relabeling_input_order_and_rejected_schemas_and_witnesses(self):
        rng = Random(20261028)
        for _ in range(80):
            q = 3
            rows = tuple(
                r for r in product(range(q), repeat=3) if rng.randrange(3) == 0
            )
            permutations = [rng.sample(range(q), q) for _ in range(3)]
            shuffled = tuple(
                tuple(permutations[axis][v] for axis, v in enumerate(r))
                for r in reversed(rows)
            )
            p, other = PerfectThreeMatching(q, rows), PerfectThreeMatching(q, shuffled)
            self.assertEqual(count(p), count(other))
            self.assertEqual(set(models(p)), set(oracle_models(p)))
        single = set_relation_to_ilp(
            PerfectThreeMatching(1, ((0, 0, 0),)),
            source_id="perfect-3-dimensional-matching",
        ).target
        self.assertEqual((single.parameters["m"], single.parameters["nnz"]), (1, 1))
        invalid = [
            lambda: perfect_matching_to_x3c(ThreeMatching((1, 1, 1), ((0, 0, 0),), 0)),
            lambda: perfect_to_matching(ThreeMatching((1, 1, 1), ((0, 0, 0),), 0)),
            lambda: SetPacking(1, ((1,),), 0),
            lambda: SetPacking(0, (), True),
            lambda: ExactThreeCover(1, ()),
            lambda: ExactThreeCover(3, ((0, 1),)),
            lambda: ExactThreeCover(3, ((0, 1, 2), (2, 1, 0))),
            lambda: ThreeMatching((1, 1), (), 0),
            lambda: ThreeMatching((1, 1, 1), ((True, 0, 0),), 0),
            lambda: ThreeMatching((1, 1, 1), ((0, 0, 0), (0, 0, 0)), 0),
            lambda: PerfectThreeMatching(-1, ()),
            lambda: PerfectThreeMatching(1, ((0, 0, 1),)),
        ]
        for constructor in invalid:
            with self.assertRaises(ValueError):
                constructor()
        for p in (
            SetPacking(0, ((),), 0),
            ExactThreeCover(3, ((0, 1, 2),)),
            ThreeMatching((1, 1, 1), ((0, 0, 0),), 1),
            PerfectThreeMatching(1, ((0, 0, 0),)),
        ):
            self.assertFalse(p.accepts((1,)))
            self.assertFalse(p.accepts((False, True)))
            self.assertFalse(p.accepts([True]))


if __name__ == "__main__":
    unittest.main()
