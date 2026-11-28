"""Independent enumeration, inverse maps, and gadget boundary regressions."""

import itertools as it
import math
import unittest
from collections import Counter

from np.graphs import Graph, brute_cycles, cycles, dfs_cycles
from np.hamiltonian import (cnf_to_directed_cycle, cycle_to_cnf,
                            directed_to_undirected, graph_identity, _port_graph,
                            undirected_to_directed)
from np.model import CNF
from np.oracles import brute_models
from np.solvers import models
from np.verify import audit_witnesses


def all_graphs(n, directed=True):
    edges = tuple((u, v) for u in range(n) for v in range(n)
                  if u != v and (directed or u < v))
    for mask in range(1 << len(edges)):
        yield Graph(n, tuple(e for i, e in enumerate(edges) if mask >> i & 1), directed)


class NativeGraphTests(unittest.TestCase):
    def test_all_small_graphs_against_permutations(self):
        totals = []
        for directed, limit in ((True, 4), (False, 5)):
            total = 0
            for n in range(limit + 1):
                for graph in all_graphs(n, directed):
                    expected = set(brute_cycles(graph))
                    actual = list(cycles(graph))
                    self.assertEqual(set(actual), expected)
                    self.assertEqual(len(actual), len(expected))
                    if n <= 3:
                        self.assertEqual(set(dfs_cycles(graph)), expected)
                    audit_witnesses(graph_identity(graph), expected, actual)
                    total += 1
            totals.append(total)
        self.assertEqual(totals, [4166, 1100])

    def test_witness_and_graph_boundaries(self):
        triangle = Graph(3, ((0, 1), (1, 2), (2, 0)), False)
        for bad in ((1, 2, 0), (0, 2, 1), (0, 1, 1), (), (0, True, 2)):
            self.assertFalse(triangle.accepts(bad))
        self.assertTrue(triangle.accepts((0, 1, 2)))
        self.assertFalse(Graph(1, ()).accepts((0,)))
        self.assertTrue(Graph(2, ((0, 1), (1, 0))).accepts((0, 1)))
        self.assertFalse(Graph(2, ((0, 1),), False).accepts((0, 1)))
        for args in ((-1, ()), (2, ((0, 0),)), (2, ((0, 2),))):
            with self.assertRaises(ValueError):
                Graph(*args)


class HamiltonianReductionTests(unittest.TestCase):
    def check_forward(self, problem, source_id="sat", check_decision=True):
        expected = set(brute_models(problem))
        reduction = cnf_to_directed_cycle(problem, source_id=source_id)
        result = audit_witnesses(reduction, expected, cycles(reduction.target))
        self.assertEqual(result.source_count, result.target_count)
        if check_decision:
            decision = cnf_to_directed_cycle(problem, source_id=source_id, parsimonious=False)
            target = list(cycles(decision.target))
            audit_witnesses(decision, expected, target)
            fibers = Counter(decision.decode(w) for w in target)
            for bits in expected:
                wanted = math.prod(sum(bits[abs(lit)-1] == (lit > 0) for lit in c)
                                   for c in problem.clauses)
                self.assertEqual(fibers[bits], wanted)

    def test_all_522_normalized_formulas_through_two_variables(self):
        total = 0
        for n in range(3):
            clauses = tuple(tuple(sign*(i+1) for i, sign in enumerate(signs) if sign)
                            for signs in it.product((-1, 0, 1), repeat=n))
            for mask in range(1 << len(clauses)):
                self.check_forward(CNF(n, tuple(c for i, c in enumerate(clauses) if mask >> i & 1)))
                total += 1
        self.assertEqual(total, 522)

    def test_all_eight_clause_subsets_and_unused_variables_and_empty_clause(self):
        clauses = tuple(tuple(sign*(i+1) for i, sign in enumerate(signs))
                        for signs in it.product((-1, 1), repeat=3))
        for mask in range(256):
            chosen = tuple(c for i, c in enumerate(clauses) if mask >> i & 1)
            self.check_forward(CNF(3, chosen), "3sat")
            self.check_forward(CNF(4, chosen), "3sat")
            self.check_forward(CNF(3, chosen + ((),)), "3sat")

    def test_all_3304_three_variable_formulas_with_at_most_three_clauses(self):
        clauses = tuple(tuple(sign*(i+1) for i, sign in enumerate(signs) if sign)
                        for signs in it.product((-1, 0, 1), repeat=3))
        total = 0
        for m in range(4):
            for chosen in it.combinations(clauses, m):
                self.check_forward(CNF(3, chosen))
                total += 1
        self.assertEqual(total, 3304)

    def test_raw_literals_duplicates_tautologies_and_long_clauses(self):
        for width in range(5):
            for clause in it.product((-2, -1, 1, 2), repeat=width):
                self.check_forward(CNF(2, (clause,)))
        for problem in (CNF(6, ((1, 2, 3, 4, 5, 6),)),
                        CNF(5, ((1, -2, 3, -4), (-1, 5))),
                        CNF(3, ((1, 1, -1), (2, 2), (-3, -3)))):
            self.check_forward(problem)

    def test_gate_uniqueness_and_signed_exact_one_ports(self):
        for a, b in it.product((False, True), repeat=2):
            completions = [(z, u, v, w) for z, u, v, w in it.product((False, True), repeat=4)
                           if sum((a, not z, u)) == 1 and sum((b, not z, v)) == 1
                           and sum((u, v, w)) == 1]
            z = a or b
            u, v = z and not a, z and not b
            self.assertEqual(completions, [(z, u, v, not (u or v))])
        self.assertEqual([(f, t) for f, t in it.product((False, True), repeat=2)
                          if sum((f, f, t)) == 1], [(False, True)])
        for clause in it.product((-2, -1, 1, 2), repeat=3):
            graph, layout = _port_graph([1, 2], [clause], mandatory=True)
            decoded = []
            for cycle in cycles(graph):
                position = {v: i for i, v in enumerate(cycle)}
                decoded.append(tuple(position[layout["rows"][v][0]] < position[layout["rows"][v][-1]]
                                     for v in (1, 2)))
            expected = {b for b in it.product((False, True), repeat=2)
                        if sum(b[abs(lit)-1] == (lit > 0) for lit in clause) == 1}
            self.assertEqual(set(decoded), expected)
            self.assertEqual(len(decoded), len(expected))

    def test_reverse_encodings_both_domains_and_widths(self):
        for directed in (True, False):
            for n in range(4):
                for graph in all_graphs(n, directed):
                    expected = set(brute_cycles(graph))
                    for width_three in (False, True):
                        reduction = cycle_to_cnf(graph, width_three=width_three)
                        audit_witnesses(reduction, expected, brute_models(reduction.target))
                        if width_three:
                            self.assertTrue(reduction.target.is_3cnf)
        # Exercise prefix auxiliaries too; independent permutation source oracle.
        for graph in all_graphs(4):
            for width_three in (False, True):
                reduction = cycle_to_cnf(graph, width_three=width_three)
                audit_witnesses(reduction, brute_cycles(graph), models(reduction.target))

    def test_directed_to_undirected_bijection(self):
        for n in range(5):
            for graph in all_graphs(n):
                reduction = directed_to_undirected(graph)
                actual = list(cycles(reduction.target))
                audit_witnesses(reduction, brute_cycles(graph), actual)
                if n <= 2:
                    self.assertEqual(set(actual), set(brute_cycles(reduction.target)))

    def test_nonparsimonious_variants_have_unequal_counts(self):
        formula = CNF(3, ((1, 2, 3),))
        bij = cnf_to_directed_cycle(formula)
        dec = cnf_to_directed_cycle(formula, parsimonious=False)
        self.assertEqual((len(list(brute_models(formula))), len(list(cycles(bij.target))),
                          len(list(cycles(dec.target)))), (7, 7, 12))
        graph = Graph(3, tuple((u, v) for u in range(3) for v in range(3) if u != v))
        unrooted = cycle_to_cnf(graph, root=False)
        self.assertEqual(audit_witnesses(unrooted, brute_cycles(graph), models(unrooted.target)).target_count, 6)
        undirected = Graph(3, graph.edges, False)
        unoriented = cycle_to_cnf(undirected, canonical_orientation=False)
        self.assertEqual(audit_witnesses(unoriented, brute_cycles(undirected), models(unoriented.target)).target_count, 2)

    def test_reverse_graph_direction_factor_two_and_small_graph_exceptions(self):
        for n in range(6):
            for graph in all_graphs(n, False):
                reduction = undirected_to_directed(graph)
                audit = audit_witnesses(reduction, brute_cycles(graph), cycles(reduction.target))
                self.assertEqual(audit.target_count, 2*audit.source_count)

    def test_row_separator_regression(self):
        reduction = cnf_to_directed_cycle(CNF(2, ((1, 2),)))
        self.assertEqual(len(list(cycles(reduction.target))), 3)
        # Suppressing separators admits row re-entry via shared constraint ports.
        edges = set(reduction.target.edges)
        removed = set(reduction.metadata["connectors"])
        for bridge in removed:
            incoming = [u for u, v in edges if v == bridge]
            outgoing = [v for u, v in edges if u == bridge]
            edges = {(u, v) for u, v in edges if bridge not in (u, v)}
            edges.update(it.product(incoming, outgoing))
        labels = {v: i for i, v in enumerate(v for v in range(reduction.target.nvertices) if v not in removed)}
        broken = Graph(len(labels), tuple((labels[u], labels[v]) for u, v in edges))
        self.assertEqual((broken.nvertices, len(list(cycles(broken)))), (68, 5))


if __name__ == "__main__":
    unittest.main()
