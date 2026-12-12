"""Remove exclusions implied by the verifier's retained permutation matrix."""

from np.model import CNF
from np.encodings.functional import domain_to_cnf
from np.graphs import Graph
from np.reductions import Reduction
from np.rubin import HamiltonianPath


def compact(p, formula, *, width_three):
    if formula.nvars == 0:
        return formula
    g = p.graph
    n = g.nvertices
    # Each axis has n at-least-one rows and n blocks of binary exclusions.
    # Narrowing adds private OR gates only to the 2n at-least-one rows.
    axis_rows = 2*n*(1 + n*(n-1)//2 + (3*max(n-3,0) if width_three else 0))
    kept = list(formula.clauses[:axis_rows])
    clauses = iter(formula.clauses[axis_rows:])
    adjacency = tuple(frozenset(row) for row in g.adjacency)
    for _ in range(n-1):
        for u, neighbors in enumerate(adjacency):
            for v in range(n):
                if v not in neighbors:
                    row = next(clauses)
                    if u != v:
                        kept.append(row)
    if not g.directed:
        for u in range(n):
            for v in range(u+1):
                row = next(clauses)
                if u != v:
                    kept.append(row)
    kept.extend(clauses)
    return CNF(formula.nvars,tuple(kept))


def division(p, *, width_three):
    """Use a free reversal tag on the undirected domain of order at least two."""
    g = p.graph
    if not isinstance(p,HamiltonianPath) or g.directed or g.nvertices<2:
        raise ValueError('reversal requires an undirected Hamiltonian path instance of order at least two')
    arcs = tuple((u,v) for u,neighbors in enumerate(g.adjacency) for v in neighbors)
    twin = HamiltonianPath(Graph(g.nvertices,arcs,True))
    base = domain_to_cnf(twin,source_id='directed-hamiltonian-path',width_three=width_three)
    target = compact(twin,base.target,width_three=width_three)

    def encode(path, tag):
        return base.encode(path[::-1] if tag else path)

    def decode(bits):
        path = base.decode(bits)
        return (path,0) if path[0]<path[-1] else (path[::-1],1)

    return Reduction('path-reversal-reference','undirected-hamiltonian-path',base.target_id,p,target,
                     'constant_factor',target.size,lambda bits: decode(bits)[0],None,
                     {'count_factor':2},encode,decode)
