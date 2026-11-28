"""Independent color, mapping, matching and gadget-fiber checks."""

from itertools import product, combinations, permutations
from math import factorial
import random
import unittest

from np.graphs import Graph
from np.model import CNF
from np.families.color_lists import ListColoring3, Precoloring3
from np.families.graph_maps import GraphMapping, KINDS, initial_domains
from np.families.csp import FiniteCSP
from np.families.all_different import matching, supported_domains
from np.transforms.graph_maps import (
    sat_to_precoloring,
    precoloring_to_lists,
    lists_to_precoloring,
    lists_to_csp,
    csp_to_typed_map,
    csp_to_compact_map,
    graph_map_to_csp,
)
from np.transforms.constraints import csp_to_cnf
from np.counting_contracts import (
    factor_contract,
    registry_factor,
    factor_fields,
    validate_factor_fields,
    evaluated_route_factor,
)
from np.formulas import entry_for_reduction
from np.routing import compose_reductions
from np.reductions import count_factor, recover_count
from np.lab import models, count, oracle_models
from np.verify import audit_witnesses


def graphs(n, directed):
    edges = (
        tuple((i, j) for i in range(n) for j in range(n) if i != j)
        if directed
        else tuple(combinations(range(n), 2))
    )
    return tuple(
        Graph(n, tuple(e for j, e in enumerate(edges) if mask >> j & 1), directed)
        for mask in range(1 << len(edges))
    )


class GraphMapFamilyTests(unittest.TestCase):
    def audit(self, r, *, independent_target=False):
        target = oracle_models(r.target) if independent_target else models(r.target)
        return audit_witnesses(r, oracle_models(r.source), target)

    def agree(self, p):
        expected = set(oracle_models(p))
        actual = list(models(p))
        self.assertEqual(len(actual), len(set(actual)))
        self.assertEqual(set(actual), expected)
        self.assertEqual(count(p), len(expected))

    def test_all_small_list_and_precoloring_instances_and_both_maps(self):
        lists = tuple(tuple(c for c in range(3) if mask >> c & 1) for mask in range(8))
        for n in range(4):
            for g in graphs(n, False):
                for allowed in product(lists, repeat=n):
                    p = ListColoring3(g, allowed)
                    self.agree(p)
                    self.audit(lists_to_precoloring(p))
                    self.audit(lists_to_csp(p))
                for values in product((None, 0, 1, 2), repeat=n):
                    fixed = tuple((i, a) for i, a in enumerate(values) if a is not None)
                    p = Precoloring3(g, fixed)
                    self.agree(p)
                    self.audit(precoloring_to_lists(p))
                    self.audit(lists_to_csp(p, source_id="precoloring-extension-3"))
        self.assertEqual(
            count(ListColoring3(Graph(100, (), False), ((0, 1, 2),) * 100)), 3**100
        )
        self.assertEqual(count(Precoloring3(Graph(100, (), False), ((0, 1),))), 3**99)

    def test_palette_compiler_all_small_cnfs_raw_literals_and_eight_clause_subsets(
        self,
    ):
        cases = []
        for n in range(3):
            clauses = tuple(
                tuple(
                    i + 1 if b else -i - 1 for i, b in enumerate(row) if b is not None
                )
                for row in product((None, False, True), repeat=n)
            )
            cases.extend(
                CNF(n, tuple(c for j, c in enumerate(clauses) if mask >> j & 1))
                for mask in range(1 << len(clauses))
            )
        self.assertEqual(len(cases), 522)
        cases += [
            CNF(2, (row,))
            for w in range(5)
            for row in product((1, -1, 2, -2), repeat=w)
        ]
        clauses = tuple(product((-1, 1), (-2, 2), (-3, 3)))
        cases += [
            CNF(3, tuple(c for j, c in enumerate(clauses) if mask >> j & 1))
            for mask in range(256)
        ]
        for p in cases:
            r = sat_to_precoloring(p)
            self.audit(r)
            self.assertEqual(count(r.target), len(list(oracle_models(p))))

    def test_all_small_graph_maps_directions_injectivity_and_induced_non_edges(self):
        for directed in (False, True):
            fixtures = tuple(g for n in range(4) for g in graphs(n, directed))
            for g in fixtures:
                for h in fixtures:
                    for kind in KINDS:
                        p = GraphMapping(g, h, kind)
                        self.agree(p)
                        if max(g.nvertices, h.nvertices) <= 2:
                            self.audit(graph_map_to_csp(p))
        empty = Graph(2, (), False)
        edge = Graph(2, ((0, 1),), False)
        self.assertEqual(
            [count(GraphMapping(empty, edge, k)) for k in KINDS], [4, 2, 0]
        )
        self.assertEqual(
            count(GraphMapping(Graph(100, (), False), Graph(2, (), False))), 1 << 100
        )
        complete = Graph(100, tuple(combinations(range(100), 2)), False)
        for kind in KINDS:
            self.assertEqual(
                count(GraphMapping(complete, complete, kind)), factorial(100)
            )

    def test_every_small_matching_domain_vector_and_supported_values(self):
        for h in range(4):
            for n in range(4):
                for domains in product(range(1 << h), repeat=n):
                    solutions = tuple(
                        w
                        for w in permutations(range(h), n)
                        if all(d & (1 << a) for d, a in zip(domains, w))
                    )
                    actual = matching(domains)
                    self.assertEqual(actual is None, not bool(solutions))
                    if solutions:
                        self.assertIn(actual, solutions)
                        expected = tuple(
                            sum(1 << a for a in {w[v] for w in solutions})
                            for v in range(n)
                        )
                    else:
                        expected = None
                    self.assertEqual(supported_domains(domains), expected)
                    for v, d in enumerate(domains):
                        for a in range(h):
                            result = matching(domains, (v, a))
                            self.assertEqual(
                                result is not None, any(w[v] == a for w in solutions)
                            )

    def test_all_ternary_support_tables_exact_dag_and_factorial_clique_fibers(self):
        rows = tuple(product((0, 1), repeat=3))
        for mask in range(256):
            p = FiniteCSP(
                ((0, 1),) * 3,
                (
                    (
                        (0, 1, 2),
                        tuple(row for j, row in enumerate(rows) if mask >> j & 1),
                    ),
                ),
            )
            for kind in KINDS:
                exact = csp_to_typed_map(p, target_id=kind)
                self.audit(exact)
                compact = csp_to_compact_map(p, target_id=kind)
                result = self.audit(compact)
                self.assertEqual(
                    count_factor(compact), 1 if not mask else 6 if mask == 255 else 24
                )
                self.assertEqual(
                    recover_count(compact, result.target_count), result.source_count
                )
                self.assertEqual(count(exact.target), result.source_count)
                self.assertEqual(count(compact.target), result.target_count)
                if mask:
                    self.assertLess(
                        compact.target.pattern.nvertices
                        + compact.target.host.nvertices,
                        exact.target.pattern.nvertices + exact.target.host.nvertices,
                    )

    def test_scaffold_empty_domains_zero_arity_unused_and_independent_tiny_targets(
        self,
    ):
        cases = [
            FiniteCSP((), ()),
            FiniteCSP(((0, 1),), ()),
            FiniteCSP(((),), ()),
            FiniteCSP((), (((), ((),)),)),
            FiniteCSP((), (((), ()),)),
            FiniteCSP(((2, 7), (9,)), (((0, 0), ((2, 2), (2, 7), (7, 7))),)),
            FiniteCSP(((0, 1), (1 << 128,)), ()),
        ]
        for p in cases:
            for kind in KINDS:
                r = csp_to_typed_map(p, target_id=kind)
                self.audit(r)
                if len(p.domains) + len(p.tables) <= 1:
                    self.audit(r, independent_target=True)
                self.audit(csp_to_compact_map(p, target_id=kind))
        p = FiniteCSP(((0, 1),) * 2, (((0, 1), ((0, 0), (1, 1))),))
        r = csp_to_typed_map(p)
        self.assertEqual(
            (r.target.pattern.nvertices, len(r.target.pattern.edges),
             r.target.host.nvertices, len(r.target.host.edges)),
            (8, 12, 11, 20),
        )
        domains = initial_domains(r.target)
        # The longest-path bounds fix the entire scaffold without source metadata.
        for v in range(5):
            self.assertEqual(domains[v], 1 << v)

    def test_instance_dependent_factor_programs_composition_and_rejected_corruption(
        self,
    ):
        for n in range(4):
            p = FiniteCSP(((0, 1),) * n, ())
            first = csp_to_compact_map(p)
            second = graph_map_to_csp(first.target)
            third = csp_to_cnf(second.target, source_id="binary-csp")
            stages = (first, second, third)
            identifiers = ("factor", "binary", "sat")
            entries = [
                {**entry_for_reduction(r), "id": i} for i, r in zip(identifiers, stages)
            ]
            record = factor_fields(entries)
            result = compose_reductions(stages, variant_ids=identifiers)
            self.assertTrue(validate_factor_fields(record, entries))
            self.assertEqual(
                evaluated_route_factor(record, result.metadata["parameter_snapshots"]),
                factorial(n),
            )
            self.assertEqual(registry_factor(entries[0], p), factorial(n))
            self.audit(result)
            corrupt = {**record, "count_factor": -1}
            self.assertFalse(validate_factor_fields(corrupt, entries))
            with self.assertRaises(ValueError):
                evaluated_route_factor(
                    {"count_factor_program": []}, result.metadata["parameter_snapshots"]
                )
        self.assertIsNone(
            factor_contract(dict(counting="constant_factor", count_factor=-1))
        )
        self.assertIsNone(
            factor_contract(
                dict(counting="constant_factor", count_factor="observed ratio")
            )
        )

    def test_seeded_maps_scaffold_renaming_and_bad_inputs(self):
        rng = random.Random(39043)
        for _ in range(80):
            directed = bool(rng.randrange(2))
            g = Graph(
                4,
                tuple(
                    (i, j)
                    for i in range(4)
                    for j in range(4)
                    if i != j and (directed or i < j) and rng.randrange(2)
                ),
                directed,
            )
            h = Graph(
                4,
                tuple(
                    (i, j)
                    for i in range(4)
                    for j in range(4)
                    if i != j and (directed or i < j) and rng.randrange(2)
                ),
                directed,
            )
            for kind in KINDS:
                p = GraphMapping(g, h, kind)
                self.agree(p)
                self.audit(graph_map_to_csp(p))
        p = FiniteCSP(((0, 1), (3, 7)), (((0, 1), ((0, 3), (1, 7))),))
        r = csp_to_typed_map(p)
        host = r.target.host
        order = list(range(host.nvertices))
        rng.shuffle(order)
        renamed = Graph(
            host.nvertices, tuple((order[a], order[b]) for a, b in host.edges), True
        )
        self.assertEqual(count(GraphMapping(r.target.pattern, renamed)), 2)
        invalid = [
            lambda: ListColoring3(Graph(1, (), False), ()),
            lambda: ListColoring3(Graph(1, (), False), ((True,),)),
            lambda: Precoloring3(Graph(1, (), False), ((0, 3),)),
            lambda: Precoloring3(Graph(2, ((0, 1),)), ()),
            lambda: GraphMapping(Graph(1, ()), Graph(1, (), False)),
        ]
        for f in invalid:
            with self.assertRaises(ValueError):
                f()


if __name__ == "__main__":
    unittest.main()
