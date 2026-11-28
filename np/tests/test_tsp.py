import itertools as it
import unittest

from np.graphs import brute_cycles
from np.model import CNF
from np.tests.test_hamiltonian import all_graphs
from np.tsp import TSP, brute_tours, hamiltonian_to_tsp, tours
from np.verify import audit_witnesses


class TSPTests(unittest.TestCase):
    def test_hamiltonian_bijection_all_1100_undirected_graphs(self):
        for n in range(6):
            for graph in all_graphs(n, False):
                reduction = hamiltonian_to_tsp(graph)
                actual = list(tours(reduction.target))
                self.assertEqual(set(actual), set(brute_tours(reduction.target)))
                audit_witnesses(reduction, brute_cycles(graph), actual)

    def test_weight_budget_and_bit_boundaries(self):
        for weights in it.product(range(4), repeat=3):
            a, b, c = weights
            matrix = ((0, a, b), (a, 0, c), (b, c, 0))
            for budget in range(16):
                problem = TSP(matrix, budget, 2, 4)
                self.assertEqual(list(tours(problem)), list(brute_tours(problem)))
                self.assertEqual(bool(list(tours(problem))), sum(weights) <= budget)
        for args in ((((0, 4), (4, 0)), 0, 2, 1),
                     (((0,),), 2, 1, 1), (((0,),), 0, 0, 1),
                     (((0, 1), (0, 0)), 0, 1, 1), (((1,),), 0, 1, 1)):
            with self.assertRaises(ValueError):
                TSP(*args)

    def test_declared_parameters(self):
        problem = CNF(4, ((1, 2, 3), ()), width_bound=3)
        self.assertEqual([problem.parameters[k] for k in ("n", "m", "k", "k_bound", "L")], [4, 2, 3, 3, 3])
        self.assertEqual(CNF(4, ()).parameters["k"], 0)
        with self.assertRaises(ValueError):
            CNF(4, ((1, 2, 3, 4),), width_bound=3)
        problem = TSP(((0, 3, 2), (3, 0, 1), (2, 1, 0)), 6, 2, 3)
        self.assertEqual(problem.parameters["integer_payload_bits"], 9)
        self.assertEqual(problem.parameters["tour_sum_bound"], 9)


if __name__ == "__main__":
    unittest.main()
