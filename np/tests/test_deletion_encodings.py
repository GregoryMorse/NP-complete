"""Unique CNF extensions, polynomial fallbacks and exact gadget inverses."""

from itertools import combinations, product
from math import comb
from unittest.mock import patch
import unittest

from np.model import CNF
from np.graphs import Graph
from np.circuits import CircuitCNF
from np.families.deletions import GraphDeletion, KINDS
from np.encodings.logic import Logic
from np.encodings.cardinality import upper, ENCODINGS
from np.encodings.functional import ArithmeticCircuit
from np.encodings.deletion_cnf import cycle_clauses
from np.transforms.deletions import (
    threecnf_to_deletion,
    deletion_to_cnf,
    deletion_cnf_frontier,
)
from np.lab import models, count, oracle_models
from np.reductions import count_factor, encode_with_tag, recover_count
from np.verify import audit_witnesses
from np.tests.test_deletion_native import graphs, fan, ports


def small_cnfs():
    for n in range(3):
        choices = tuple(
            tuple((i + 1) * value for i, value in enumerate(values) if value)
            for values in product((-1, 0, 1), repeat=n)
        )
        for mask in range(1 << len(choices)):
            yield CNF(n, tuple(row for j, row in enumerate(choices) if mask & (1 << j)))


class DeletionEncodingTests(unittest.TestCase):
    def audit(self, r, expected=None):
        return audit_witnesses(
            r,
            oracle_models(r.source) if expected is None else expected,
            models(r.target),
        )

    def test_compact_arc_deletion_counts_and_exact_reference(self):
        kind = "directed-feedback-arc-set"
        cases = (
            (CNF(0, ()), 1),
            (CNF(1, ()), 2),
            (CNF(2, ()), 4),
            (CNF(3, ()), 8),
            (CNF(3, ((2,),)), 4),
            (CNF(2, ((1, -2),)), 1),
            (CNF(2, ((1,), (-1,))), 2),
            (CNF(2, ((1, -1), (2, 2), (2,))), 2),
            (CNF(1, ((),)), 1),
        )
        for source, factor in cases:
            with self.subTest(source=source):
                exact = threecnf_to_deletion(source, target_id=kind)
                compact = threecnf_to_deletion(source, target_id=kind, arc_division=True)
                original_words = tuple(oracle_models(source))
                exact_words = tuple(oracle_models(exact.target))
                compact_words = tuple(oracle_models(compact.target))
                audit_witnesses(exact, original_words, exact_words)
                audit_witnesses(compact, original_words, compact_words)
                self.assertEqual(set(compact_words), set(models(compact.target)))
                self.assertEqual(count_factor(compact), factor)
                self.assertEqual(recover_count(compact, len(compact_words)), len(exact_words))
                if factor > 1:
                    self.assertLess(compact.target.graph.nvertices, exact.target.graph.nvertices)
                    self.assertLess(compact.target.slots, exact.target.slots)
                    if original_words:
                        self.assertGreater(len(compact_words), len(exact_words))
                else:
                    self.assertEqual(compact.target, exact.target)
        compact = threecnf_to_deletion(CNF(1, ()), target_id=kind, arc_division=True)
        for bad_tag in (-1, 2, True):
            with self.assertRaises(ValueError):
                encode_with_tag(compact, (False,), bad_tag)
        with self.assertRaises(ValueError):
            recover_count(compact, 3)

    def test_compact_arc_deletion_in_counted_composition(self):
        from np.counting_contracts import evaluated_route_factor, factor_fields
        from np.formulas import entry_for_reduction
        from np.reductions import cnf_to_3cnf
        from np.routing import compose_reductions

        source = CNF(2, ((1,),))
        first = cnf_to_3cnf(source)
        compact = threecnf_to_deletion(
            first.target, target_id="directed-feedback-arc-set", arc_division=True
        )
        route = compose_reductions((first, compact))
        factor = factor_fields((entry_for_reduction(first), entry_for_reduction(compact)))
        self.assertEqual(evaluated_route_factor(factor, route.metadata["parameter_snapshots"]), 2)
        self.assertEqual(count_factor(route), 2)
        self.audit(route)

    def test_one_copy_fan_decision_repairs_and_rational_counts(self):
        profiles = (
            (CNF(0, ()), 0),
            (CNF(1, ()), 1),
            (CNF(2, ()), 2),
            (CNF(3, ((2,),)), 2),
            (CNF(2, ((1, -2),)), 0),
            (CNF(2, ((1,), (-1,))), 1),
            (CNF(2, ((1, -1), (2, 2), (2,))), 1),
            (CNF(1, ((),)), 0),
        )
        kinds = ("feedback-vertex-set", "odd-cycle-transversal")
        for (source, unused), kind in product(profiles, kinds):
            with self.subTest(source=source, kind=kind):
                ref = threecnf_to_deletion(source, target_id=kind)
                compact = threecnf_to_deletion(source, target_id=kind, fan_decision=True)
                inputs = tuple(oracle_models(source))
                reference = tuple(oracle_models(ref.target))
                actual = tuple(oracle_models(compact.target))
                self.assertEqual(compact.counting, "decision_only")
                self.assertEqual(len(reference), len(inputs))
                self.assertEqual(len(actual) * 2**unused, len(inputs) * 3**unused)
                self.assertEqual(set(actual), set(models(compact.target)))
                result = audit_witnesses(compact, inputs, actual)
                for w in inputs:
                    x = compact.encode(w)
                    self.assertIn(x, actual)
                    self.assertEqual(compact.decode(x), w)
                self.assertEqual(ref.target.graph.nvertices - compact.target.graph.nvertices, unused)
                self.assertEqual(len(ref.target.graph.edges) - len(compact.target.graph.edges), 2 * unused)
                if inputs and unused:
                    self.assertGreater(len(actual), len(reference))
                    self.assertNotEqual(len(actual) % len(inputs), 0)
                    self.assertLess(result.minimum_fiber, result.maximum_fiber)
                if not unused:
                    self.assertEqual(compact.target, ref.target)
        with self.assertRaises(ValueError):
            threecnf_to_deletion(CNF(1, ()), target_id="directed-feedback-arc-set", fan_decision=True)

    def test_cardinality_all_small_bounds_modes_sizes_and_full_fibers(self):
        total = 0
        for n in range(8):
            for bound in range(-1, n + 2):
                expected = {
                    w for w in product((False, True), repeat=n) if sum(w) <= bound
                }
                for encoding, three in product(ENCODINGS, (False, True)):
                    c = CircuitCNF(n, width_three=three)
                    a = ArithmeticCircuit(n, width_three=three)
                    for backend in (c, a):
                        upper(
                            Logic(backend),
                            tuple(range(1, n + 1)),
                            bound,
                            encoding=encoding,
                        )
                    target = c.finish()
                    self.assertEqual(target.parameters, a.parameters)
                    actual = set(models(target))
                    self.assertEqual({w[:n] for w in actual}, expected)
                    self.assertEqual(len(actual), len(expected))
                    if n <= 3:
                        self.assertEqual(set(oracle_models(target)), actual)
                    total += 1
        self.assertEqual(total, 416)

    def test_signed_repeated_literals_and_logic_constant_sharing(self):
        for literals in ((1, 1, -2), (-1, 2, -1, 2), (1, -1, 2, -2)):
            for bound in range(5):
                for encoding in ENCODINGS:
                    c = CircuitCNF(2)
                    upper(Logic(c), literals, bound, encoding=encoding)
                    actual = tuple(models(c.finish()))
                    expected = {
                        w
                        for w in product((False, True), repeat=2)
                        if sum(w[abs(x) - 1] == (x > 0) for x in literals) <= bound
                    }
                    self.assertEqual({w[:2] for w in actual}, expected)
                    self.assertEqual(len(actual), len(expected))
        c = CircuitCNF(2)
        logic = Logic(c)
        a = logic.and_(1, 2)
        self.assertEqual(a, logic.and_(2, 1))
        self.assertEqual(logic.or_(1, -1), logic.true)
        self.assertEqual(logic.xor(1, -1), logic.true)
        self.assertEqual(logic.and_(1, -1), logic.false)
        for w in product((False, True), repeat=2):
            self.assertTrue(c.finish().accepts(c.evaluate(w)))

    def test_all_tiny_outgoing_graphs_modes_widths_and_inverse_maps(self):
        total = 0
        for kind in KINDS:
            directed = kind.startswith("directed-")
            for n in range(4):
                for graph in graphs(n, directed):
                    for k in (-1, 0, 1, GraphDeletion(graph, 0, kind).slots):
                        p = GraphDeletion(graph, k, kind)
                        expected = tuple(oracle_models(p))
                        for card, method, three in product(
                            ENCODINGS, ("cycles", "reachability"), (False, True)
                        ):
                            self.audit(
                                deletion_to_cnf(
                                    p,
                                    width_three=three,
                                    cardinality_encoding=card,
                                    graph_encoding=method,
                                ),
                                expected,
                            )
                            total += 1
        self.assertEqual(total, 10496)

    def test_all_small_cnfs_full_eight_clause_family_and_raw_literal_occurrences(self):
        sources = list(small_cnfs())
        clauses = tuple(product((1, -1), (2, -2), (3, -3)))
        sources.extend(
            CNF(3, tuple(row for j, row in enumerate(clauses) if mask & (1 << j)))
            for mask in range(256)
        )
        for width in range(4):
            sources.extend(
                CNF(2, (row,)) for row in product((1, -1, 2, -2), repeat=width)
            )
        total = independent = 0
        for p in sources:
            expected = tuple(oracle_models(p))
            for kind in KINDS:
                r = threecnf_to_deletion(p, target_id=kind)
                self.audit(r, expected)
                self.assertEqual(count(r.target), len(expected))
                work = sum(
                    comb(r.target.slots, j)
                    for j in range(min(r.target.slots, r.target.threshold) + 1)
                )
                if work <= 2000:
                    self.assertEqual(
                        set(oracle_models(r.target)), set(models(r.target))
                    )
                    independent += 1
                total += 1
        self.assertEqual((len(sources), total), (863, 3452))
        self.assertGreater(independent, 1000)

    def test_tight_cover_partition_compacts_all_four_domains_back_into_sat(self):
        source = CNF(3, ((1, 2, 3),))
        for kind in KINDS:
            first = threecnf_to_deletion(source, target_id=kind)
            witnesses = tuple(models(first.target))
            for three in (False, True):
                second = deletion_to_cnf(first.target, width_three=three)
                self.audit(second, witnesses)
                q = second.target.parameters
                self.assertEqual(
                    (q["n"], q["m"], q["L"], q["k"]),
                    (3, 1, 3, 3),
                )
        for kind in KINDS:
            first = threecnf_to_deletion(CNF(100, ()), target_id=kind)
            self.assertEqual(count(first.target), 1 << 100)
            second = deletion_to_cnf(first.target)
            self.assertEqual(
                (second.target.nvars, len(second.target.clauses)), (100, 0)
            )
            self.assertEqual(count(second.target), 1 << 100)
            zero = (False,) * 100
            self.assertEqual(
                first.decode(second.decode(second.encode(first.encode(zero)))), zero
            )

    def test_invalid_clique_certificate_preserves_exact_cover_fallback(self):
        cycle = Graph(4, ((0, 1), (0, 3), (1, 2), (2, 3)), False)
        arcs = tuple(arc for a, b in cycle.edges for arc in ((a, b), (b, a)))
        cases = (
            GraphDeletion(Graph(4, arcs, True), 2, 'directed-feedback-vertex-set'),
            GraphDeletion(fan(cycle, 2), 2, 'feedback-vertex-set'),
        )
        invalid = (0b0101, 0b1010)  # Neither pair of opposite vertices is a clique.
        for source in cases:
            expected = tuple(tuple(i in cover for i in range(source.slots)) for cover in ((0, 2), (1, 3)))
            for width_three in (False, True):
                with self.subTest(kind=source.kind, width_three=width_three):
                    with patch('np.families.deletion_views.independent_sets.clique_partition', return_value=invalid):
                        reduction = deletion_to_cnf(source, width_three=width_three, graph_encoding='cycles')
                        self.audit(reduction, expected)

    def test_registered_mixed_bundles_keep_exact_sizes_and_raw_counts(self):
        cases = (
            (CNF(2, ((1,),)), 2, 2, ((9, 11), (5, 6), (12, 15), (9, 11))),
            (CNF(2, ((1, -2),)), 4, 3, ((18, 33), (7, 22), (14, 29), (18, 33))),
            (CNF(3, ((1, -1, 2),)), 3, 8, ((12, 15), (6, 6), (18, 24), (12, 15))),
            (CNF(2, ((1,), ())), -1, 0, ((0, 0),) * len(KINDS)),
        )
        for source, budget, witnesses, sizes in cases:
            for kind, (vertices, edges) in zip(KINDS, sizes, strict=True):
                with self.subTest(source=source, kind=kind):
                    result = threecnf_to_deletion(source, target_id=kind)
                    target = result.target
                    self.assertEqual((target.graph.nvertices, len(target.graph.edges)), (vertices, edges))
                    self.assertEqual(target.threshold, budget)
                    self.assertEqual(count(target), witnesses)
                    self.audit(result)

    def test_graph_only_table_recognition_relabeling_and_rejected_ambiguity(self):
        from np.families.cover_tables import recognize
        from np.families.deletion_views import CoverView, cover_view
        from np.families.independent_sets import clique_partition

        for p in small_cnfs():
            first = threecnf_to_deletion(p, target_id="directed-feedback-vertex-set")
            if first.target.threshold <= 0:
                continue
            second = deletion_to_cnf(first.target)
            self.audit(second, tuple(models(first.target)))
        # Reordering vertices may change the greedy partition; recognition may
        # fall back, but the raw relation and both inverse laws must survive.
        p = threecnf_to_deletion(
            CNF(2, ((1, -2),)), target_id="directed-feedback-vertex-set"
        ).target
        n = p.graph.nvertices
        permutation = tuple(reversed(range(n)))
        relabeled = GraphDeletion(
            Graph(
                n,
                tuple((permutation[a], permutation[b]) for a, b in p.graph.edges),
                True,
            ),
            p.threshold,
            p.kind,
        )
        self.audit(deletion_to_cnf(relabeled))
        # A tight triangle has three choices, not a functional zero-input row.
        view = CoverView(3, (0, 1, 2), ((0, 1), (0, 2), (1, 2)))
        self.assertIsNone(recognize(view, (7,)))
        # Two row vertices with the same pattern are distinct witnesses.
        view = CoverView(
            5, tuple(range(5)), ((0, 1), (2, 3), (2, 4), (3, 4), (0, 2), (0, 3), (1, 4))
        )
        self.assertIsNone(recognize(view, (3, 28)))
        self.assertIsNotNone(cover_view(p))
        partition = clique_partition(cover_view(p).conflicts, (1 << p.slots) - 1)
        self.assertIsNotNone(recognize(cover_view(p), partition))

    def test_slack_fibers_are_not_falsely_normalized_or_divided(self):
        base = Graph(2, ((0, 1),), False)
        cases = [
            GraphDeletion(fan(base, 2), 2, kind)
            for kind in ("feedback-vertex-set", "odd-cycle-transversal")
        ]
        cases.append(GraphDeletion(ports(base, 2), 2, "directed-feedback-arc-set"))
        for p in cases:
            expected = tuple(oracle_models(p))
            self.assertEqual(len(expected), 27 if p.arcs else 9)
            for three in (False, True):
                r = deletion_to_cnf(p, width_three=three)
                self.audit(r, expected)
                self.assertGreaterEqual(r.target.nvars, p.slots)
            fibers = {}
            from np.families.deletion_views import cover_view

            view = cover_view(p)
            for w in expected:
                key = tuple(w[v] for v in view.original)
                fibers[key] = fibers.get(key, 0) + 1
            self.assertEqual(
                sorted(fibers.values()), [1, 13, 13] if p.arcs else [1, 4, 4]
            )

    def test_polynomial_cycle_enumeration_fallback_and_large_assignment_evaluation(
        self,
    ):
        graph = Graph(
            9, tuple((a, b) for a in range(9) for b in range(9) if a != b), True
        )
        p = GraphDeletion(graph, len(graph.edges), "directed-feedback-arc-set")
        self.assertIsNone(cycle_clauses(graph, p.kind))
        for three in (False, True):
            r = deletion_to_cnf(p, width_three=three, graph_encoding="cycles")
            self.assertLessEqual(r.target.nvars, p.slots + 1 + 2 * graph.nvertices**3)
            for w in ((True,) * p.slots, tuple(a > b for a, b in graph.edges)):
                self.assertTrue(p.accepts(w))
                target = r.encode(w)
                self.assertTrue(r.target.accepts(target))
                self.assertEqual(r.decode(target), w)
            with self.assertRaises(ValueError):
                r.encode((False,) * p.slots)

    def test_actual_frontiers_and_rejected_encoding_options(self):
        examples = [
            GraphDeletion(
                Graph(5, tuple((v, (v + 1) % 5) for v in range(5)), False), 2, kind
            )
            for kind in ("feedback-vertex-set", "odd-cycle-transversal")
        ]
        examples.append(
            GraphDeletion(
                Graph(4, ((0, 1), (1, 2), (2, 3), (3, 0), (1, 0)), True),
                2,
                "directed-feedback-arc-set",
            )
        )
        for p in examples:
            for three in (False, True):
                frontier = deletion_cnf_frontier(p, width_three=three)
                self.assertTrue(frontier)
                costs = [
                    tuple(r.target.parameters[key] for key in ("n", "m", "L", "k"))
                    for r in frontier
                ]
                for r, cost in zip(frontier, costs):
                    self.audit(r)
                    self.assertFalse(
                        any(
                            other != cost and all(a <= b for a, b in zip(other, cost))
                            for other in costs
                        )
                    )
            with self.assertRaises(ValueError):
                deletion_to_cnf(p, graph_encoding="wrong")
            with self.assertRaises(ValueError):
                deletion_to_cnf(p, cardinality_encoding="wrong")

    def test_wide_bounds_and_constructor_solver_independence(self):
        g = Graph(3, ((0, 1), (1, 2), (0, 2)), False)
        for k in (-(1 << 127), 1 << 127):
            p = GraphDeletion(g, k)
            self.audit(deletion_to_cnf(p))
            self.assertEqual(count(p), 0 if k < 0 else 7)
        with (
            patch("np.lab.solve", side_effect=AssertionError("solver in constructor")),
            patch("np.lab.count", side_effect=AssertionError("counter in constructor")),
            patch(
                "np.classic.threecnf_to_independent_set",
                side_effect=AssertionError("public reduction chain"),
            ),
        ):
            for kind in KINDS:
                r = threecnf_to_deletion(CNF(2, ((1, -2),)), target_id=kind)
                deletion_to_cnf(r.target)
        with self.assertRaises(ValueError):
            threecnf_to_deletion(CNF(1, ()), target_id="unknown")
        with self.assertRaises(ValueError):
            threecnf_to_deletion(CNF(4, ((1, 2, 3, 4),)))


if __name__ == "__main__":
    unittest.main()
