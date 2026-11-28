"""Unsigned cost frontiers, metric scenarios, and exact tight-budget transfers."""
import copy
import itertools as it
import unittest

from np.graphs import Graph, brute_cycles
from np.model import CNF
from np.oracles import brute_models
from np.registry import build_reduction, registry
from np.routing import build_route, route_registry
from np.solvers import models
from np.tests.test_hamiltonian import all_graphs
from np.tools.build_tsp_costs import update
from np.tsp import TSP, brute_tours, hamiltonian_to_tsp, tours, tsp_to_cnf
from np.verify import audit_witnesses


class TSPCostTests(unittest.TestCase):
    def test_both_encodings_all_1100_graphs_with_independent_counts(self):
        cases = strict = 0
        for n in range(6):
            for graph in all_graphs(n, False):
                original = list(brute_cycles(graph))
                ordinary = build_reduction('H05Z', graph)
                metric = build_reduction('H05', graph)
                self.assertEqual(hamiltonian_to_tsp(graph).target, ordinary.target)
                for reduction in (ordinary, metric):
                    target = list(tours(reduction.target))
                    self.assertEqual(set(target), set(brute_tours(reduction.target)))
                    audit_witnesses(reduction, original, target)
                for u, v in it.combinations(range(n), 2):
                    self.assertEqual(ordinary.target.weights[u][v]+1, metric.target.weights[u][v])
                left = ordinary.target.parameters['integer_payload_bits']
                right = metric.target.parameters['integer_payload_bits']
                self.assertLessEqual(left, right)
                if n >= 3:
                    self.assertLess(left, right)
                    strict += 1
                self.assertEqual((ordinary.target.bit_width, ordinary.target.budget_bits, ordinary.target.budget), (1, 1, 0))
                cases += 1
        self.assertEqual((cases, strict), (1100, 1096))

    def test_positive_metric_scenario_and_nonmetric_positive_control(self):
        graph = Graph(4, ((0, 1), (1, 2), (2, 3), (3, 0)), False)
        compact, metric = (hamiltonian_to_tsp(graph, zero_one=mode) for mode in (True, False))
        self.assertEqual([r.target.parameters['integer_payload_bits'] for r in (compact, metric)], [7, 15])
        self.assertEqual([len(list(brute_tours(r.target))) for r in (compact, metric)], [1, 1])
        self.assertGreater(compact.target.weights[0][2], compact.target.weights[0][1]+compact.target.weights[1][2])
        for u, v, w in it.product(range(4), repeat=3):
            self.assertLessEqual(metric.target.weights[u][w], metric.target.weights[u][v]+metric.target.weights[v][w])
        self.assertTrue(all(metric.target.weights[u][v] > 0 for u, v in it.combinations(range(4), 2)))
        for r in (compact, metric):
            for inline in (False, True):
                reduction = tsp_to_cnf(r.target, width_three=inline)
                audit_witnesses(reduction, brute_tours(r.target), models(reduction.target))

    def test_bit_boundaries_and_unsigned_input_validation(self):
        for n in (0, 1, 2, 3, 4, 127, 128, 129, 255, 256, 257):
            graph = Graph(n, (), False)
            ordinary, metric = (hamiltonian_to_tsp(graph, zero_one=mode) for mode in (True, False))
            self.assertEqual(metric.target.budget_bits, max(1, n.bit_length()))
            self.assertEqual(metric.target.budget, n)
            self.assertEqual(ordinary.target.parameters['integer_payload_bits'], n*(n-1)//2+1)
            self.assertEqual(list(tours(ordinary.target)), [])
            self.assertEqual(list(tours(metric.target)), [])
        for mode in (0, 1, None, 'metric'):
            with self.assertRaises(ValueError):
                hamiltonian_to_tsp(Graph(0, (), False), zero_one=mode)
        with self.assertRaises(ValueError):
            hamiltonian_to_tsp(Graph(0, (), True))

    def test_ordinary_routes_prefer_one_bit_and_metric_references_remain(self):
        data = route_registry()['routes']
        self.assertTrue(all('H05' not in r['steps'] for r in data if r['admission'] != 'reference'))
        for source in ('sat', '3sat'):
            for f in (CNF(0, ()), CNF(0, ((),))):
                ordinary = build_route('C01-sat-tsp' if source == 'sat' else 'C02-3sat-tsp', f)
                metric = build_route('CREF-metric-'+source+'-tsp', f)
                for r in (ordinary, metric):
                    audit_witnesses(r, brute_models(f), tours(r.target))
                self.assertEqual(ordinary.target.bit_width, 1)
                self.assertEqual(metric.target.bit_width, 2)
        for graph in (Graph(0, ()), Graph(2, ((0, 1), (1, 0))), Graph(3, ((0, 1), (1, 2), (2, 0)))):
            for identifier in ('C03-dhc-tsp', 'CREF-metric-dhc-tsp'):
                r = build_route(identifier, graph)
                audit_witnesses(r, brute_cycles(graph), tours(r.target))

    def test_cost_shift_and_tight_support_all_729_four_vertex_matrices(self):
        edges = tuple(it.combinations(range(4), 2))
        for values in it.product(range(3), repeat=6):
            weights = [[0]*4 for _ in range(4)]
            for (u, v), value in zip(edges, values):
                weights[u][v] = weights[v][u] = value
            base = min(values)
            support = Graph(4, tuple(edge for edge, value in zip(edges, values) if value == base), False)
            shifted = tuple(tuple(0 if u == v else weights[u][v]-base for v in range(4)) for u in range(4))
            for budget in range(9):
                problem = TSP(weights, budget, 2, 4)
                expected = set(brute_tours(problem))
                self.assertEqual(set(tours(problem)), expected)
                if budget < 4*base:
                    self.assertEqual(expected, set())
                else:
                    normalized = TSP(shifted, budget-4*base, 2, 4)
                    self.assertEqual(set(brute_tours(normalized)), expected)
                if budget == 4*base:
                    self.assertEqual(set(brute_cycles(support)), expected)
        # Saturating subtraction cannot replace the required budget guard.
        original = TSP(((0, 1, 1), (1, 0, 1), (1, 1, 0)), 0, 1, 1)
        invalid_shift = TSP(((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 1, 1)
        self.assertEqual((len(list(brute_tours(original))), len(list(brute_tours(invalid_shift)))), (0, 1))
        slack = TSP(((0, 0, 1), (0, 0, 1), (1, 1, 0)), 2, 1, 2)
        support = Graph(3, ((0, 1),), False)
        self.assertEqual((len(list(brute_tours(slack))), len(list(brute_cycles(support)))), (1, 0))

    def test_scenario_registry_migration_is_idempotent(self):
        data = registry()
        before = copy.deepcopy(data)
        update(data)
        self.assertEqual(data, before)
        entries = [e for e in data['implementations'] if e['function'] == 'hamiltonian_to_tsp']
        self.assertEqual({e['id'] for e in entries}, {'H05', 'H05Z'})
        self.assertEqual({e['output_scenario'] for e in entries}, {'positive_metric', 'ordinary_unsigned'})


if __name__ == '__main__':
    unittest.main()
