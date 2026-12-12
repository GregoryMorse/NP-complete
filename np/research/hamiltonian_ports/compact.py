"""Contract the final interior guard of each occupied logical port row."""

from np.graphs import Graph, GraphSize
from np.reductions import Reduction


def contract(graph, layout):
    """Use a layout emitted by the directed guarded SAT port construction."""
    if not graph.directed or graph.nvertices != layout['logical_vertices']:
        raise ValueError('expected a logical directed port graph and its layout')
    removed = {row[-2]:row[-1] for v,row in layout['rows'].items() if layout['occurrences'][v]}
    endpoints = {row[-1]:(row[-2],row[-3]) for v,row in layout['rows'].items()
                 if layout['occurrences'][v]}
    retained = tuple(u for u in range(graph.nvertices) if u not in removed)
    labels = {u:i for i,u in enumerate(retained)}
    representatives = tuple(labels[removed.get(u,u)] for u in range(graph.nvertices))
    target = Graph(len(retained),tuple((representatives[u],representatives[v]) for u,v in graph.edges
                                       if representatives[u] != representatives[v]))
    expected = GraphSize(graph.nvertices-len(removed),len(graph.edges)-2*len(removed))
    assert target.size == expected

    def encode(word):
        if not graph.accepts(word):
            raise ValueError('invalid original tour')
        return tuple(labels[u] for u in word if u not in removed)

    def decode(word):
        if not target.accepts(word):
            raise ValueError('invalid compact tour')
        original = tuple(retained[label] for label in word)
        expanded = []
        for i,u in enumerate(original):
            if u not in endpoints:
                expanded.append(u)
                continue
            guard,port = endpoints[u]
            following = original[(i+1)%len(original)]
            expanded.extend((u,guard) if following == port else (guard,u))
        result = tuple(expanded)
        if not graph.accepts(result):
            raise AssertionError('contracted tour does not expand through the specified row ends')
        return result

    return Reduction('guarded-row-final-contraction','directed-hamiltonian-cycle','directed-hamiltonian-cycle',
                     graph,target,'bijective',expected,decode,encode,{'removed_guards':len(removed)})
