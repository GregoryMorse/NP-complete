"""Commuting partial states and graph deductions, not just full counts."""

import itertools as it
import unittest

from np.graphs import Graph, brute_cycles, cycles
from np.hamiltonian import cnf_to_directed_cycle
from np.model import CNF
from np.oracles import brute_models


def arcs(cycle):
    return {(u, cycle[(i+1) % len(cycle)]) for i, u in enumerate(cycle)}


class GraphTransferTests(unittest.TestCase):
    def test_all_729_arc_partial_states_on_complete_directed_triangle(self):
        graph = Graph(3, tuple((u, v) for u in range(3) for v in range(3) if u != v))
        witnesses = list(brute_cycles(graph))
        for state in it.product((-1, 0, 1), repeat=6):
            required = {e for e, value in zip(graph.edges, state) if value == 1}
            forbidden = {e for e, value in zip(graph.edges, state) if value == -1}
            expected = {w for w in witnesses if required <= arcs(w) and not forbidden & arcs(w)}
            actual = list(cycles(graph, required_arcs=required, forbidden_arcs=forbidden))
            self.assertEqual(set(actual), expected)
            self.assertEqual(len(actual), len(expected))

    def test_source_cubes_trace_to_native_row_entry_arc_states(self):
        for problem in (CNF(0, ()), CNF(2, ()), CNF(2, ((1,),)),
                        CNF(2, ((1, 2),)), CNF(2, ((1, 2), (-1, -2))),
                        CNF(3, ((1, 2), (2, -3))), CNF(1, ((1,), (-1,)))):
            reduction = cnf_to_directed_cycle(problem)
            for partial in it.product((None, False, True), repeat=problem.nvars):
                expected = {reduction.encode(bits) for bits in brute_models(problem)
                            if all(value is None or value == bits[i] for i, value in enumerate(partial))}
                required = []
                for variable, value in enumerate(partial, 1):
                    if value is None:
                        continue
                    layout = reduction.metadata
                    index = layout["row_order"].index(variable)
                    entry = 0 if index == 0 else layout["connectors"][index-1]
                    row = layout["rows"][variable]
                    required.append((entry, row[0] if value else row[-1]))
                actual = set(cycles(reduction.target, required_arcs=required))
                self.assertEqual(actual, expected)

    def test_proper_subtour_nogoods_are_valid_but_full_cycle_is_allowed(self):
        graph = Graph(4, tuple((u, v) for u in range(4) for v in range(4) if u != v))
        witnesses = list(brute_cycles(graph))
        for length in (2, 3):
            for path in it.permutations(range(4), length):
                closed = arcs(path)
                self.assertTrue(all(not closed <= arcs(w) for w in witnesses))
                self.assertEqual(list(cycles(graph, required_arcs=closed)), [])
        for witness in witnesses:
            self.assertEqual(list(cycles(graph, required_arcs=arcs(witness))), [witness])

    def test_arc_constraints_are_validated(self):
        graph = Graph(3, ((0, 1), (1, 2), (2, 0)))
        self.assertEqual(list(cycles(graph, required_arcs=((0, 2),))), [])
        with self.assertRaises(ValueError):
            list(cycles(graph, forbidden_arcs=((0, 3),)))
        with self.assertRaises(ValueError):
            list(cycles(Graph(3, graph.edges, False), required_arcs=((0, 1),)))


if __name__ == "__main__":
    unittest.main()
