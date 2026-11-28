import itertools as it
import unittest

from np.graphs import Graph,brute_cycles,cycles,dfs_cycles
from np.rubin import (HamiltonianPath,brute_paths,paths,path_to_cycle,
                      spanning_path_messages,underlying_connectivity)
from np.tests.test_hamiltonian import all_graphs
from np.verify import audit_witnesses


class RubinTests(unittest.TestCase):
    def test_published_universal_vertex_gadget_and_native_paths_all_small_graphs(self):
        total = 0
        for directed,limit in ((True,4),(False,5)):
            for n in range(limit+1):
                for graph in all_graphs(n,directed):
                    source = HamiltonianPath(graph)
                    expected = list(brute_paths(source))
                    actual = list(paths(source))
                    self.assertEqual(set(actual),set(expected))
                    self.assertEqual(len(actual),len(expected))
                    reduction = path_to_cycle(source)
                    audit_witnesses(reduction,expected,cycles(reduction.target))
                    total += 1
        self.assertEqual(total,5266)

    def test_fixed_root_attachments_preserve_exactly_the_admitted_endpoints(self):
        profiles = filtered_positive = 0
        for directed in (False, True):
            for n in range(1 if directed else 2, 4):
                masks = range(1 << n)
                candidates = (list(it.product(masks, repeat=2)) if directed
                              else [(mask, mask) for mask in masks])
                decision_correct = set(candidates)
                for graph in all_graphs(n, directed):
                    paths = tuple(brute_paths(HamiltonianPath(graph)))
                    backbone = [(u + 1, v + 1) for u, v in graph.edges]
                    for outgoing, incoming in candidates:
                        edges = backbone + [(0, v + 1) for v in range(n) if outgoing & (1 << v)]
                        if directed:
                            edges.extend((v + 1, 0) for v in range(n) if incoming & (1 << v))
                        target = Graph(n + 1, tuple(edges), directed)
                        actual = set(brute_cycles(target))
                        expected = {(0,) + tuple(v + 1 for v in path) for path in paths
                                    if outgoing & (1 << path[0]) and incoming & (1 << path[-1])}
                        self.assertEqual(actual, expected)
                        if bool(actual) != bool(paths):
                            decision_correct.discard((outgoing, incoming))
                        profiles += 1
                        filtered_positive += 0 < len(actual) < len(paths)
                self.assertEqual(decision_correct, {((1 << n) - 1,) * 2})
        self.assertEqual(profiles, 4236)
        self.assertEqual(filtered_positive, 744)

    def test_reachability_and_articulation_rules_preserve_every_small_cycle(self):
        for directed,limit in ((True,4),(False,5)):
            for n in range(limit+1):
                for graph in all_graphs(n,directed):
                    expected = set(brute_cycles(graph))
                    self.assertEqual(set(dfs_cycles(graph)),expected)
                    self.assertEqual(set(dfs_cycles(graph,reachability=False,connectivity=False)),expected)

    def test_tarjan_against_vertex_deletion_components(self):
        def components(graph,removed=None):
            remaining = set(range(graph.nvertices))-{removed}
            edges = set(graph.edges) | {(v,u) for u,v in graph.edges}
            count = 0
            while remaining:
                count += 1
                stack = [remaining.pop()]
                while stack:
                    u = stack.pop()
                    neighbors = {v for a,v in edges if a == u} & remaining
                    remaining -= neighbors
                    stack.extend(neighbors)
            return count
        for n in range(5):
            for graph in all_graphs(n):
                initial = components(graph)
                cuts = tuple(v for v in range(n) if components(graph,v)>initial)
                self.assertEqual(underlying_connectivity(graph),(cuts,initial))

    def test_separator_skeleton_needs_count_messages(self):
        component = Graph(4,((0,1),(0,2),(1,2),(1,3),(2,3)),False)
        messages = spanning_path_messages(component,(0,3))
        self.assertEqual(messages,{(0,3):2,(3,0):2})
        original = Graph(5,component.edges+((0,4),(3,4)),False)
        skeleton = Graph(4,((0,1),(1,2),(2,3),(3,0)),False)
        self.assertEqual(len(list(brute_cycles(original))),2)
        self.assertEqual(len(list(brute_cycles(skeleton))),1)
        self.assertEqual(len(list(brute_cycles(original))),messages[0,3]*len(list(brute_cycles(skeleton))))
        second = ((0,4),(0,5),(4,5),(3,4),(3,5))
        doubled = Graph(6,component.edges+second,False)
        self.assertEqual(len(list(brute_cycles(doubled))),4)

    def test_boundary_messages_and_tiny_conventions(self):
        for n in range(5):
            for graph in all_graphs(n,False):
                actual = spanning_path_messages(graph,range(n))
                expected = {pair:0 for pair in it.product(range(n),repeat=2) if pair[0]!=pair[1] or n==1}
                for path in it.permutations(range(n)):
                    if path and all(tuple(sorted(e)) in graph.edges for e in zip(path,path[1:])):
                        expected[path[0],path[-1]] += 1
                self.assertEqual(actual,expected)
        self.assertEqual(list(dfs_cycles(Graph(2,((0,1),(1,0))))),[(0,1)])
        self.assertEqual(list(paths(HamiltonianPath(Graph(0,(),False)))),[()])
        with self.assertRaises(ValueError):
            spanning_path_messages(Graph(2,(),False),(0,0))


if __name__ == "__main__":
    unittest.main()
