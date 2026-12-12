"""Native partial-state operations traced through the new square's gadgets."""

import itertools as it
import unittest

from np.graphs import Graph, brute_cycles, cycles
from np.hamiltonian import cnf_to_undirected_cycle,undirected_to_directed_bijective
from np.model import CNF
from np.oracles import brute_models


def edges_of(cycle):
    return {tuple(sorted((u,cycle[(i+1) % len(cycle)]))) for i,u in enumerate(cycle)}


class FourthSquareTransferTests(unittest.TestCase):
    def test_all_729_undirected_edge_contexts_against_permutation_oracle(self):
        graph = Graph(4,tuple((u,v) for u in range(4) for v in range(u+1,4)),False)
        witnesses = list(brute_cycles(graph))
        for state in it.product((-1,0,1),repeat=6):
            required = {e for e,value in zip(graph.edges,state) if value == 1}
            forbidden = {e for e,value in zip(graph.edges,state) if value == -1}
            expected = {w for w in witnesses if required <= edges_of(w) and not forbidden & edges_of(w)}
            actual = list(cycles(graph,required_edges=required,forbidden_edges=forbidden))
            self.assertEqual(set(actual),expected)
            self.assertEqual(len(actual),len(expected))

    def test_sat_cubes_trace_to_native_undirected_port_edges(self):
        for problem in (CNF(2,()),CNF(2,((1,2),)),CNF(2,((1,),(-2,))),
                        CNF(3,((1,2),(2,-3)))):
            reduction = cnf_to_undirected_cycle(problem)
            layout = reduction.metadata
            for partial in it.product((None,False,True),repeat=problem.nvars):
                expected = {reduction.encode(bits) for bits in brute_models(problem)
                            if all(value is None or bits[i] == value for i,value in enumerate(partial))}
                required = []
                for variable,value in enumerate(partial,1):
                    if value is None: continue
                    index = layout["row_order"].index(variable)
                    entry = 0 if index == 0 else layout["connectors"][index-1]
                    row = layout["rows"][variable]
                    endpoint = row[0] if value else row[-1]
                    required.append((3*entry+2,3*endpoint))
                actual = set(cycles(reduction.target,required_edges=required))
                self.assertEqual(actual,expected)

    def check_selector_trace(self, graph, constrained):
        reduction = undirected_to_directed_bijective(graph)
        layout = reduction.metadata
        anchor = layout["anchor"]
        external = layout.get("external", {v: v for v in range(graph.nvertices)})
        source = list(brute_cycles(graph))
        for state in it.product((-1,0,1),repeat=len(constrained)):
            required = {e for e,value in zip(constrained,state) if value == 1}
            forbidden = {e for e,value in zip(constrained,state) if value == -1}
            expected = {reduction.encode(w) for w in source
                        if required <= edges_of(w) and not forbidden & edges_of(w)}
            actual = []
            required_neighbors = {v if u == anchor else u for u,v in required if anchor in (u,v)}
            forbidden_neighbors = {v if u == anchor else u for u,v in forbidden if anchor in (u,v)}
            forbidden_arcs = [(external[u],external[v]) for u,v in forbidden if anchor not in (u,v)]
            forbidden_arcs += [(v,u) for u,v in forbidden_arcs]
            choices = [((external[u],external[v]),(external[v],external[u]))
                       for u,v in required if anchor not in (u,v)]
            for index,pair in enumerate(layout["pairs"]):
                if not required_neighbors <= set(pair) or forbidden_neighbors & set(pair): continue
                if "choices" in layout:
                    variable = layout["choices"][index]
                    row_index = layout["row_order"].index(variable)
                    entry = 0 if row_index == 0 else layout["connectors"][row_index-1]
                    select = ((entry, layout["rows"][variable][0]),)
                else:
                    select = ((anchor, pair[0]), (pair[1], anchor))
                for orientations in it.product(*choices):
                    actual.extend(cycles(reduction.target,required_arcs=select+orientations,
                                         forbidden_arcs=forbidden_arcs))
            self.assertEqual(set(actual),expected)
            self.assertEqual(len(actual),len(expected))

    def test_compact_selector_trace_all_729_source_edge_contexts(self):
        graph = Graph(4, tuple(it.combinations(range(4), 2)), False)
        self.check_selector_trace(graph, graph.edges)

    def test_guarded_selector_trace_on_anchor_and_nonanchor_edges(self):
        graph = Graph(5, tuple(it.combinations(range(5), 2)), False)
        self.check_selector_trace(graph, ((0, 1), (0, 2), (1, 2)))


if __name__ == "__main__":
    unittest.main()
