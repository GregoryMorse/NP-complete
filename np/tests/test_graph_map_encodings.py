"""Direct graph-map SAT size frontiers and executable dynamic count programs."""

import copy
import unittest
from itertools import product
from unittest.mock import patch

from np.counting_contracts import factor_contract, factor_fields
from np.families.color_lists import ListColoring3, Precoloring3
from np.families.csp import FiniteCSP
from np.families.graph_maps import KINDS, GraphMapping
from np.formulas import entry_for_reduction, formula_spec
from np.graphs import Graph
from np.lab import models, oracle_models
from np.model import CNF
from np.reductions import count_factor
from np.routing import approved_count_fallback, build_route
from np.tests.test_graph_map_family import graphs
from np.transforms.constraints import csp_to_cnf
from np.transforms.graph_maps import (
    csp_to_compact_map,
    graph_map_cnf_frontier,
    graph_map_to_cnf,
    graph_map_to_csp,
    lists_to_precoloring,
    precoloring_to_lists,
    sat_to_precoloring,
)
from np.verify import audit_witnesses


class GraphMapEncodingTests(unittest.TestCase):
    def audit(self, r):
        return audit_witnesses(r, oracle_models(r.source), models(r.target))

    def test_direct_mapping_cnf_all_tiny_pairs_widths_and_six_presets(self):
        for directed in (False, True):
            sources = tuple(g for n in range(3) for g in graphs(n, directed))
            hosts = tuple(g for n in range(4) for g in graphs(n, directed))
            for g in sources:
                for h in hosts:
                    for kind in KINDS:
                        p = GraphMapping(g, h, kind)
                        for three in (False, True):
                            for domain in ("direct", "compact", "binary"):
                                for relation in ("forbidden", "supports"):
                                    self.audit(
                                        graph_map_to_cnf(
                                            p,
                                            width_three=three,
                                            domain_encoding=domain,
                                            relation_encoding=relation,
                                        )
                                    )

    def test_sparse_host_mixed_quotas_and_crossing_size_vectors(self):
        edge = Graph(2, ((0, 1),), False)
        star = Graph(8, tuple((0, v) for v in range(1, 8)), False)
        p = GraphMapping(edge, star)
        sizes = []
        for d in ("direct", "compact"):
            for r in ("forbidden", "supports"):
                reduction = graph_map_to_cnf(p, domain_encoding=d, relation_encoding=r)
                self.audit(reduction)
                q = reduction.target.parameters
                sizes.append((q["n"], q["m"], q["L"]))
        self.assertEqual(
            sizes, [(16, 108, 228), (30, 101, 240), (26, 98, 208), (40, 91, 220)]
        )
        for three in (False, True):
            for relation in ("forbidden", "supports"):
                self.audit(
                    graph_map_to_cnf(
                        p,
                        width_three=three,
                        domain_encoding="binary",
                        relation_encoding=relation,
                    )
                )
            frontier = graph_map_cnf_frontier(p, width_three=three)
            self.assertTrue(frontier)
            costs = [
                tuple(r.target.parameters[k] for k in ("n", "m", "L", "k"))
                for r in frontier
            ]
            for a in costs:
                self.assertFalse(
                    any(b != a and all(x <= y for x, y in zip(b, a)) for b in costs)
                )
        p = GraphMapping(Graph(3, ((0, 1), (1, 2)), False), star)
        for three in (False, True):
            for quota in range(4):
                for supports in range(3):
                    self.audit(
                        graph_map_to_cnf(
                            p,
                            width_three=three,
                            domain_encoding=quota,
                            relation_encoding={"11": supports},
                        )
                    )
        for d, r in (
            (-1, "forbidden"),
            (4, "supports"),
            ("unknown", "forbidden"),
            ("direct", {"11": 3}),
            ("direct", {"bad": 1}),
            ("direct", {"11": True}),
        ):
            with self.assertRaises(ValueError):
                graph_map_to_cnf(p, domain_encoding=d, relation_encoding=r)

    def test_dynamic_factor_route_admission_execution_and_tamper_rejection(self):
        source = FiniteCSP(((0, 1),) * 2, ())
        first = csp_to_compact_map(source)
        second = graph_map_to_csp(first.target)
        third = csp_to_cnf(second.target, source_id="binary-csp")
        ids = ("test-factor", "test-binary", "test-sat")
        entries = [
            {**entry_for_reduction(r), "id": i}
            for i, r in zip(ids, (first, second, third))
        ]
        evidence = dict(
            status="tested",
            direct=True,
            witness_argument_recorded=True,
            boundary_tests_passed=True,
            counting_tests_passed=True,
            positive_fixture="test-positive",
            positive_counting_passed=True,
        )
        for entry in entries:
            entry.update(evidence)
            if entry["counting"] == "constant_factor":
                entry.update(
                    uniform_fiber_proved=True,
                    strict_fixture="test-strict",
                    strict_counting_passed=True,
                )
        record = dict(
            id="test-dynamic",
            source="finite-csp",
            target="sat",
            steps=list(ids),
            counting="constant_factor",
            admission="count_recovery_fallback",
            status="tested",
            witness_argument_recorded=True,
            boundary_tests_passed=True,
            counting_tests_passed=True,
            uniform_fiber_proved=True,
            review_scope="registered_implementations_only",
            review_basis="no_direct_count_recovery_in_current_registry",
            parameter_program=[
                dict(variant=e["id"], formula=formula_spec(e)) for e in entries
            ],
            **factor_fields(entries),
        )
        data = {"implementations": entries}
        self.assertTrue(approved_count_fallback(record, data))
        with (
            patch("np.routing._route_index", return_value={record["id"]: record}),
            patch("np.registry.registry", return_value=data),
        ):
            routed = build_route(record["id"], source)
            self.assertEqual(count_factor(routed), 2)
            self.assertEqual(self.audit(routed).target_count, 8)
            broken = copy.deepcopy(record)
            broken["count_factor_program"][0]["contract"]["expression"] = (
                "factorial(k_clique+1)"
            )
            self.assertFalse(approved_count_fallback(broken, data))
            with patch("np.routing._route_index", return_value={broken["id"]: broken}):
                with self.assertRaises(AssertionError):
                    build_route(broken["id"], source)
        self.assertIsNone(
            factor_contract(
                dict(
                    counting="constant_factor",
                    count_factor=2,
                    count_factor_kind="observed",
                )
            )
        )

    def test_structural_compaction_and_exact_precoloring_roundtrip(self):
        self.assertEqual(sat_to_precoloring(CNF(0, ())).target.graph.nvertices, 0)
        self.assertEqual(sat_to_precoloring(CNF(3, ())).target.graph.nvertices, 4)
        p = Precoloring3(Graph(3, ((0, 1), (1, 2)), False), ((0, 2),))
        self.assertEqual(lists_to_precoloring(precoloring_to_lists(p).target).target, p)
        p = ListColoring3(Graph(2, ((0, 1),), False), ((0,), (1, 2)))
        r = lists_to_precoloring(p)
        self.assertEqual(r.target.graph, p.graph)
        self.assertEqual(r.target.fixed, ((0, 0),))
        self.audit(r)
        original = {"11": 1}
        r = graph_map_to_cnf(
            GraphMapping(
                Graph(2, ((0, 1),), False),
                Graph(8, tuple((0, v) for v in range(1, 8)), False),
            ),
            relation_encoding=original,
        )
        original["11"] = 0
        self.audit(r)

    def test_exact_one_terminal_truth_fibers_and_size_algebra(self):
        from np.circuits import CircuitCNF
        from np.encodings.exact_one import emit
        from np.encodings.functional import ArithmeticCircuit

        for d in range(8):
            for three, compact in product((False, True), repeat=2):
                c = CircuitCNF(d, constant=False, width_three=three)
                a = ArithmeticCircuit(d, constant=False, width_three=three)
                for backend in (c, a):
                    emit(backend, range(1, d + 1), compact=compact)
                target = c.finish()
                self.assertEqual(target.parameters, a.parameters)
                fibers = {}
                for w in product((False, True), repeat=target.nvars):
                    if target.accepts(w):
                        fibers[w[:d]] = fibers.get(w[:d], 0) + 1
                self.assertEqual(
                    fibers,
                    {w: 1 for w in product((False, True), repeat=d) if sum(w) == 1},
                )
                if d >= 4 and (three or compact):
                    self.assertEqual(
                        (target.nvars, len(target.clauses), target.parameters["L"]),
                        (2 * d - 3, 4 * d - 8, 9 * d - 18),
                    )

    def test_binary_constant_bound_all_small_values_and_literal_aliases(self):
        from np.encodings.binary_domains import upper_bound_clauses

        words = [tuple(range(1, width + 1)) for width in range(6)]
        words += [(1, -1, 1), (-2, 1, 2, -1), (-1, -1)]
        for word in words:
            for bound in range(1 << len(word)):
                clauses = tuple(upper_bound_clauses(word, bound))
                for w in product((False, True), repeat=max(map(abs, word), default=0)):
                    val = lambda literal, w=w: w[abs(literal) - 1] == (literal > 0)
                    number = sum(
                        int(val(literal)) << j for j, literal in enumerate(word)
                    )
                    self.assertEqual(
                        all(any(val(literal) for literal in row) for row in clauses),
                        number <= bound,
                    )
        for invalid in (-1, 2, True):
            with self.assertRaises(ValueError):
                tuple(upper_bound_clauses((1,), invalid))


if __name__ == "__main__":
    unittest.main()
