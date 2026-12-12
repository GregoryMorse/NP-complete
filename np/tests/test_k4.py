"""K=4 admission: independent target enumeration, maps and boundary families."""

import itertools as it
import math
import unittest
from collections import Counter
from unittest.mock import patch

from np.graphs import Graph, brute_cycles, cycles
from np.hamiltonian import cnf_to_undirected_cycle, undirected_to_directed_bijective
from np.model import CNF
from np.oracles import brute_models
from np.tests.test_hamiltonian import all_graphs
from np.verify import audit_witnesses


class FourthSquareTests(unittest.TestCase):
    def check_cnf(self, problem, source_id="sat"):
        expected = set(brute_models(problem))
        for parsimonious in (True, False):
            reduction = cnf_to_undirected_cycle(problem, source_id=source_id, parsimonious=parsimonious)
            actual = list(cycles(reduction.target))
            audit_witnesses(reduction, expected, actual)
            fibers = Counter(reduction.decode(w) for w in actual)
            for bits in expected:
                wanted = (1 if parsimonious else
                          math.prod(sum(bits[abs(lit)-1] == (lit > 0) for lit in clause)
                                    for clause in problem.clauses))
                self.assertEqual(fibers[bits], wanted)

    def test_sat_to_undirected_all_522_normalized_formulas_n_at_most_two(self):
        for n in range(3):
            clauses = tuple(tuple(sign*(i+1) for i, sign in enumerate(signs) if sign)
                            for signs in it.product((-1, 0, 1), repeat=n))
            for mask in range(1 << len(clauses)):
                self.check_cnf(CNF(n, tuple(c for i, c in enumerate(clauses) if mask >> i & 1)))

    def test_3sat_to_undirected_all_eight_clause_subsets_with_boundaries(self):
        clauses = tuple(tuple(sign*(i+1) for i, sign in enumerate(signs))
                        for signs in it.product((-1, 1), repeat=3))
        for mask in range(256):
            chosen = tuple(c for i, c in enumerate(clauses) if mask >> i & 1)
            for problem in (CNF(3, chosen), CNF(4, chosen), CNF(3, chosen+((),))):
                self.check_cnf(problem, "3sat")

    def test_sat_to_undirected_all_3304_normalized_three_variable_formulas(self):
        clauses = tuple(tuple(sign*(i+1) for i, sign in enumerate(signs) if sign)
                        for signs in it.product((-1, 0, 1), repeat=3))
        for m in range(4):
            for chosen in it.combinations(clauses, m):
                self.check_cnf(CNF(3, chosen))

    def test_raw_and_long_clause_boundaries(self):
        for width in range(5):
            for clause in it.product((-2, -1, 1, 2), repeat=width):
                self.check_cnf(CNF(2, (clause,)))
        for problem in (CNF(6, ((1, 2, 3, 4, 5, 6),)),
                        CNF(5, ((1, -2, 3, -4), (-1, 5))),
                        CNF(3, ((1, 1, -1), (2, 2), (-3, -3)))):
            self.check_cnf(problem)

    def test_undirected_to_directed_all_33868_graphs_through_order_six(self):
        total = 0
        for n in range(7):
            for graph in all_graphs(n, False):
                reduction = undirected_to_directed_bijective(graph)
                expected = list(brute_cycles(graph))
                self.assertEqual(set(cycles(graph)),set(expected))
                audit_witnesses(reduction,expected,cycles(reduction.target))
                total += 1
        self.assertEqual(total, 33868)

    def test_selector_anchor_relabeling_and_nonhamiltonian_degree_three(self):
        # Petersen: all vertices degree three, but no spanning cycle.
        edges = [(i, (i+1) % 5) for i in range(5)]
        edges += [(i, i+5) for i in range(5)]
        edges += [(i+5, ((i+2) % 5)+5) for i in range(5)]
        graph = Graph(10, tuple(edges), False)
        reduction = undirected_to_directed_bijective(graph)
        result = audit_witnesses(reduction,brute_cycles(graph),cycles(reduction.target))
        self.assertEqual(result.target_count,0)
        self.assertEqual((reduction.target.nvertices, len(reduction.target.edges)), (10, 28))
        # Unique degree-two anchor is not vertex zero.
        graph = Graph(5, ((0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3)), False)
        reduction = undirected_to_directed_bijective(graph)
        self.assertEqual(reduction.metadata["anchor"], 4)
        audit_witnesses(reduction, brute_cycles(graph), cycles(reduction.target))
        # Unique degree-three anchor is also independent of the witness root.
        removed = {(1, 2), (1, 3)}
        graph = Graph(6, tuple(edge for edge in it.combinations(range(6), 2) if edge not in removed), False)
        reduction = undirected_to_directed_bijective(graph)
        self.assertEqual(reduction.metadata["anchor"], 1)
        self.assertEqual((reduction.target.nvertices, len(reduction.target.edges)), (6, 24))
        audit_witnesses(reduction, brute_cycles(graph), cycles(reduction.target))
        for perm in it.permutations(range(4)):
            graph = Graph(4, tuple((perm[u],perm[v]) for u in range(4) for v in range(u+1,4)), False)
            reduction = undirected_to_directed_bijective(graph)
            audit_witnesses(reduction, brute_cycles(graph), cycles(reduction.target))

        # Two K5 blocks share a cut vertex. The guarded branch also needs a false control.
        blocks = (range(5), range(4, 9))
        edges = tuple(edge for block in blocks for edge in it.combinations(block, 2))
        graph = Graph(9, edges, False)
        reduction = undirected_to_directed_bijective(graph)
        self.assertEqual(reduction.metadata["degree"], 4)
        self.assertEqual((reduction.target.nvertices, len(reduction.target.edges)), (75, 176))
        result = audit_witnesses(reduction, brute_cycles(graph), cycles(reduction.target))
        self.assertEqual(result.target_count, 0)

    def test_new_constructors_do_not_call_public_reductions_or_solvers(self):
        def forbidden(*args, **kwargs):
            raise AssertionError("public reduction/solver composition forbidden")
        with patch("np.hamiltonian.cnf_to_directed_cycle", forbidden), \
             patch("np.hamiltonian.directed_to_undirected", forbidden), \
             patch("np.hamiltonian.cycle_to_cnf", forbidden), \
             patch("np.solvers.models", forbidden), patch("np.graphs.cycles", forbidden):
            reduction = cnf_to_undirected_cycle(CNF(2, ((1, 2),)))
            self.assertTrue(reduction.target.accepts(reduction.encode((True, False))))
            graph = Graph(4, tuple((u,v) for u in range(4) for v in range(u+1,4)), False)
            reduction = undirected_to_directed_bijective(graph)
            self.assertTrue(reduction.target.accepts(reduction.encode((0,1,2,3))))


if __name__ == "__main__":
    unittest.main()
