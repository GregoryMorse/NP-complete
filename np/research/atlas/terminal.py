"""Exact terminal optimizers. The prefix and any witness labels stay fixed.

Each rule has a different comparison class. See Scopes.lean and README.md.
No search for solutions to the source instance occurs in these passes.
"""

from dataclasses import replace
from itertools import combinations
from math import gcd

from np.classic import signed_bits
from np.families.cuts import MaxCut
from np.graphs import Graph
from np.model import CNF
from np.reductions import Reduction
from np.registry import build_reduction
from np.transforms.cuts import cut_recipe, sat_to_cut


def antichain(rows, *, maximal=False):
    """Irredundant inclusion generators, in deterministic order."""
    rows = sorted(set(map(frozenset, rows)), key=lambda a: (len(a), sorted(a)), reverse=maximal)
    kept, seen = [], set()
    for row in rows:
        # A width-three clause has just seven proper subsets. Avoid a
        # quadratic scan of the earlier rows in a large verifier output.
        if not maximal and len(row) <= 8:
            redundant = any(frozenset(part) in seen for k in range(len(row))
                            for part in combinations(row, k))
        else:
            redundant = any((old >= row if maximal else old <= row) for old in kept)
        if not redundant:
            kept.append(row)
            seen.add(row)
    return tuple(tuple(sorted(row)) for row in kept)


def core(p):
    rows = (c for c in map(frozenset, p.clauses) if not any(-x in c for x in c))
    return CNF(p.nvars, antichain(rows), p.width_bound)


def _bounds(p):
    """Keep the strongest RHS per identical oriented left side, all distinct equalities."""
    pb = hasattr(p, 'relations')
    entries = {}
    for row, op, b in zip(p.matrix, p.relations if pb else ('<=',)*len(p.rhs), p.rhs):
        key = (row, op, b if op == '=' else None)
        better = max if op == '>=' else min
        entries[key] = better(b, entries.get(key, b))
    args = dict(matrix=tuple(k[0] for k in entries), rhs=tuple(entries.values()),
                rhs_bits=signed_bits(tuple(entries.values())))
    if pb:
        args['relations'] = tuple(k[1] for k in entries)
    return replace(p, **args)


def _sets(p, kind):
    hit = kind == 'hitting-set'
    if hit:
        return replace(p, sets=antichain(p.sets))
    groups = [[] for _ in range(p.universe)]
    for i, row in enumerate(p.sets):
        for v in row:
            groups[v].append(i)
    if kind == 'exact-cover':
        groups = list(dict.fromkeys(map(tuple, groups)))
    elif kind == 'set-packing':
        groups = antichain((a for a in groups if len(a)>1), maximal=True)
    else:
        groups = antichain(groups)
    rows = [[] for _ in p.sets]
    for j, group in enumerate(groups):
        for i in group:
            rows[i].append(j)
    return replace(p, universe=len(groups), sets=tuple(map(tuple, rows)))


def _scale(items, scalar=0):
    d = gcd(scalar, *items) or 1
    row, b = tuple(x//d for x in items), scalar//d
    return row, b, max(1, max(row, default=0).bit_length()), max(1, b.bit_length())


def _numeric(p, kind):
    if kind == 'knapsack':
        w, c, wb, cb = _scale(p.weights, p.capacity)
        v, g, vb, gb = _scale(p.profits, p.goal)
        return type(p)(w, v, c, g, wb, vb, cb, gb)
    row, b, bits, width = _scale(p.items, getattr(p, 'target', 0))
    return type(p)(row, bits) if kind == 'partition' else type(p)(row, b, bits, width)


def cut_dimensions(recipe):
    terms = recipe['coeff'].values()
    direct = sum(x>0 for x in terms)
    copies = sum(abs(x) for x in terms) - direct
    return 1+recipe['variables']+3*copies, direct+5*copies, copies


def compact_cut(p, source_id):
    """One direct edge per positive pair. Each other unit gets a private square."""
    recipe = cut_recipe(p)
    if recipe['case'] != 'general':
        return sat_to_cut(p, source_id=source_id)
    n, m, copies = cut_dimensions(recipe)
    edges, wires = [], []
    for (a, b), weight in sorted(recipe['coeff'].items()):
        if weight > 0:
            edges.append((a, b))
        for _ in range(abs(weight)-int(weight>0)):
            c = 1+recipe['variables']+3*len(wires)
            u, v = c+1, c+2
            # The tapped clone c is opposite b in the square for equality
            # and adjacent to b for negation. Each clone has one soft contact.
            square = (b, u, c, v) if weight>0 else (b, c, u, v)
            edges.extend(zip(square, square[1:]+square[:1]))
            edges.append((a, c))
            wires.append((b, weight<0))
    threshold = recipe['threshold']-recipe['hard']+4*copies
    out = MaxCut(Graph(n, tuple(edges), False), threshold)
    assert len(out.graph.edges) == m

    def encode(word):
        bits = [False, *word]
        for a, b, z in recipe['gates']:
            assert len(bits) == z
            bits.append((bits[abs(a)] == (a>0)) or (bits[abs(b)] == (b>0)))
        for b, negative in wires:
            x = bits[b]
            bits.extend((not x, x, not x) if negative else (x, not x, not x))
        return tuple(bits)

    return Reduction('compact_cut', source_id, 'max-cut', p, out, 'bijective', out.size,
                     lambda w: tuple(w[1:p.nvars+1]), encode, dict(copies=copies))


def _cover_support(g, path, endpoints=None):
    """Union of all perfect matchings of the tail/head bipartite graph.

    A dummy vertex closes a path. Two-cycles are allowed in this relaxation.
    Iterative augmenting paths and alternating SCCs avoid recursion limits.
    """
    n = g.nvertices
    adj = [list(row) for row in g.adjacency]
    if path:
        adj.append([endpoints[0]] if endpoints else list(range(n)))
        for i in ([endpoints[1]] if endpoints else range(n)):
            adj[i].append(n)
    size = len(adj)
    mate = [-1]*size
    for root in range(size):
        parent = {root: None}
        queue = [root]
        free = None
        for a in queue:
            for b in adj[a]:
                j = mate[b]
                if j == -1:
                    free = a, b
                    break
                if j not in parent:
                    parent[j] = a, b
                    queue.append(j)
            if free:
                break
        if not free:
            return Graph(n, (), g.directed)
        while free:
            a, b = free
            mate[b] = a
            free = parent[a]
    arcs = [[mate[b] for b in row] for row in adj]
    rev = [[] for _ in arcs]
    for a, row in enumerate(arcs):
        for b in row:
            rev[b].append(a)
    order, seen = [], set()
    for root in range(size):
        stack = [(root, False)]
        while stack:
            a, done = stack.pop()
            if done:
                order.append(a)
            elif a not in seen:
                seen.add(a)
                stack.append((a, True))
                stack.extend((v, False) for v in arcs[a] if v not in seen)
    part = [-1]*size
    for root in reversed(order):
        stack = [root]
        while stack:
            a = stack.pop()
            if part[a] < 0:
                part[a] = root
                stack.extend(rev[a])
    keep = tuple((a, b) for a, b in g.edges if part[a] == part[mate[b]] or
                 (not g.directed and part[b] == part[mate[a]]))
    return Graph(n, keep, g.directed)


def optimize(q, kind):
    if kind in ('sat', '3sat'):
        return core(q)
    if kind in ('binary-ilp', 'pseudo-boolean-sat'):
        return _bounds(q)
    if kind in ('set-packing', 'hitting-set', 'set-cover', 'exact-cover'):
        return _sets(q, kind)
    if kind in ('partition', 'subset-sum', 'knapsack'):
        return _numeric(q, kind)
    if kind in ('1-in-3sat', 'nae-3sat'):
        rows = set()
        for row in q.clauses:
            key = tuple(sorted(row))
            if kind == 'nae-3sat':
                key = min(key, tuple(sorted(-x for x in row)))
            rows.add(key)
        return replace(q, clauses=tuple(sorted(rows)))
    if kind in ('list-3-coloring', 'precoloring-extension-3', 'graph-coloring'):
        g = q.graph
        if kind == 'list-3-coloring':
            domains = list(map(set, q.lists))
        else:
            fixed = dict(q.fixed)
            domains = [{fixed[i]} if i in fixed else {0, 1, 2} for i in range(g.nvertices)]
        edges = tuple((a,b) for a,b in g.edges if domains[a] & domains[b])
        return replace(q, graph=Graph(g.nvertices, edges, False))
    if kind.endswith(('hamiltonian-cycle', 'hamiltonian-path')) or kind.startswith('longest-'):
        g = q if isinstance(q, Graph) else q.graph
        ends = (q.start, q.end) if kind.startswith('st-') else None
        if kind.startswith('longest-') and q.threshold < g.nvertices:
            raise ValueError('Spanning-walk threshold required')
        graph = _cover_support(g, kind.endswith('path'), ends)
        return graph if q is g else replace(q, graph=graph)
    raise ValueError(kind)


def _star(p):
    """For a star rooted at its only terminal, every subset is a tree.
    Equal positive weights and budget one weight give a pairwise AMO.
    """
    if len(p.terminals) != 1 or not p.weights or any(p.terminals[0] not in e for e in p.graph.edges):
        return None
    n = len(p.weights)
    if sum(p.weights) <= p.budget:
        return CNF(n, ())
    if len(set(p.weights)) == 1 and p.weights[0] == p.budget and n <= 256:
        return CNF(n, tuple((-i, -j) for i in range(1, n+1) for j in range(i+1, n+1)))
    return None


def terminal(key, p, source, target):
    if source=='steiner-tree' and target=='3sat':
        q = _star(p)
        if q is not None:
            return Reduction('star', source, target, p, q, 'bijective', q.size, tuple, tuple)
    if target == 'max-cut':
        return compact_cut(p, source)
    if target in ('circuit-sat', 'qubo-threshold', 'vertex-clique-partition'):
        q = core(p)
        return replace(build_reduction(key, q), source=p)
    r = build_reduction(key, p)
    out = optimize(r.target, target)
    return replace(r, target=out, predicted_size=out.size)
