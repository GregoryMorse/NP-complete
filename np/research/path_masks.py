"""Exact root attachments using local Hamiltonian path endpoint exclusions."""
from np.graphs import Graph, GraphSize
from np.reductions import Reduction
from np.rubin import path_to_cycle


def endpoint_masks(graph):
    n = graph.nvertices
    all_vertices = tuple(range(n))
    if graph.directed:
        incoming = {v for _, v in graph.edges}
        outgoing = {u for u, _ in graph.edges}
        starts = tuple(v for v in all_vertices if v not in incoming)
        ends = tuple(v for v in all_vertices if v not in outgoing)
        return starts or all_vertices, ends or all_vertices
    leaves = tuple(v for v, neighbors in enumerate(graph.adjacency) if len(neighbors) == 1)
    endpoints = leaves if len(leaves) == 2 else all_vertices
    return endpoints, endpoints


def reduce_path(problem):
    graph = problem.graph
    n = graph.nvertices
    directed = graph.directed
    if n < (1 if directed else 2):
        return path_to_cycle(problem)
    starts, ends = endpoint_masks(graph)
    edges = [(u + 1, v + 1) for u, v in graph.edges]
    edges.extend((0, v + 1) for v in starts)
    if directed:
        edges.extend((v + 1, 0) for v in ends)
    target = Graph(n + 1, tuple(edges), directed)
    size = GraphSize(n + 1, len(graph.edges) + len(starts) + (len(ends) if directed else 0))

    def encode(path):
        if not problem.accepts(path):
            raise ValueError("expected a valid canonical Hamiltonian path")
        return (0,) + tuple(v + 1 for v in path)

    def decode(cycle):
        if not target.accepts(cycle):
            raise ValueError("expected a valid rooted Hamiltonian cycle")
        path = tuple(v - 1 for v in cycle[1:])
        if not problem.accepts(path):
            raise AssertionError("root contraction did not recover a path")
        return path

    prefix = "directed" if directed else "undirected"
    return Reduction("endpoint-masks", f"{prefix}-hamiltonian-path",
                     f"{prefix}-hamiltonian-cycle", problem, target,
                     "bijective", size, decode, encode)
