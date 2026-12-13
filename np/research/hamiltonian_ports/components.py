"""Count-preserving SAT to directed tours, including bounded-component inputs.

For each component on at most three variables a directed ring has one
Hamiltonian path for each start vertex. Join consecutive rings only forward.
For general CNF use compact signed exact-one terminals and guarded rows.
"""

from itertools import product

from np.graphs import Graph, GraphSize
from np.hamiltonian import _encode_ports, _port_graph
from np.model import CNF
from np.reductions import Reduction
from np.research.exact_one_reverse.compact import compact_sat_to_exact_one
from np.rubin import HamiltonianPath

DHC = 'directed-hamiltonian-cycle'
DHP = 'directed-hamiltonian-path'


def component_tables(p):
    """Return bounded local tables, never enumerate the global product.

    None requests the general compiler. An empty table signals contradiction.
    Variables with no occurrences are independent one-variable components.
    """
    if any(not c for c in p.clauses):
        return [((), ())]
    leader = list(range(p.nvars + 1))
    groups = {v: [v] for v in range(1, p.nvars + 1)}
    for row in p.clauses:
        a = leader[abs(row[0])]
        for lit in row[1:]:
            b = leader[abs(lit)]
            if a == b:
                continue
            if len(groups[a]) + len(groups[b]) > 3:
                return None
            for v in groups.pop(b):
                leader[v] = a
                groups[a].append(v)
    clauses = {k: [] for k in groups}
    for row in p.clauses:
        clauses[leader[abs(row[0])]].append(row)
    result = []
    for key, group in groups.items():
        variables = tuple(sorted(group))
        models = []
        for bits in product((False, True), repeat=len(variables)):
            values = dict(zip(variables, bits))
            if all(any(values[abs(x)] == (x > 0) for x in row) for row in clauses[key]):
                models.append(bits)
        if not models:
            return [(variables, ())]
        result.append((variables, tuple(models)))
    # A true formula with no variables has exactly one empty assignment.
    return result or [((), ((),))]


def tour_size(p, tables, cycle):
    """Predict both costs before allocating the arcs (also used for browser limits)."""
    if tables is None:
        if any(not c for c in p.clauses):
            return GraphSize(0 if cycle else 2, 0)
        if not p.nvars:
            return GraphSize(2, 2) if cycle else GraphSize(1, 0)
        g = sum(max(0, len(c)-2) for c in p.clauses)
        t = sum(len(c) >= 2 for c in p.clauses)
        rows, constraints = p.nvars + 4*g + t, len(p.clauses) + 3*g
        return GraphSize(3*rows + 10*constraints + 1, 6*rows + 21*constraints + int(cycle))
    sizes = [len(models) for _, models in tables]
    if 0 in sizes:
        return GraphSize(0 if cycle else 2, 0)
    a = sum(q for q in sizes if q > 1) + sum(x*y for x, y in zip(sizes, sizes[1:]))
    if cycle:
        a += sizes[0] + sizes[-1]
    return GraphSize(sum(sizes) + int(cycle), a)


def _rings(p, tables, cycle):
    parts = []
    pos = int(cycle)
    for variables, models in tables:
        q = len(models)
        if not q:
            return _constant(p, False, cycle)
        parts.append((variables, models, tuple(range(pos, pos + q))))
        pos += q
    arcs = []
    for _, _, ring in parts:
        if len(ring) > 1:
            arcs.extend(zip(ring, ring[1:] + ring[:1]))
    for left, right in zip(parts, parts[1:]):
        arcs.extend(product(left[2], right[2]))
    if cycle:
        arcs.extend((0, v) for v in parts[0][2])
        arcs.extend((v, 0) for v in parts[-1][2])
    sizes = [len(part[2]) for part in parts]
    graph = Graph(pos, tuple(arcs))

    def encode(bits):
        result = [0] if cycle else []
        for variables, models, ring in parts:
            i = models.index(tuple(bits[v-1] for v in variables))
            result.extend(ring[i:] + ring[:i])
        return tuple(result)

    def decode(tour):
        word = [False] * p.nvars
        for variables, models, ring in parts:
            # Vertex labels and concatenated block offsets both start at 0
            # for a path and at 1 for a cycle rooted at 0.
            i = tour[ring[0]] - ring[0]
            for v, bit in zip(variables, models[i]):
                word[v-1] = bit
        return tuple(word)

    meta = dict(strategy='rings', sizes=sizes, variables=[part[0] for part in parts])
    return graph, encode, decode, meta


def _constant(p, value, cycle):
    if not value:
        graph = Graph(0 if cycle else 2, ())
    else:
        graph = Graph(2, ((0, 1), (1, 0))) if cycle else Graph(1, ())
    return graph, lambda _: tuple(range(graph.nvertices)), lambda _: (), dict(strategy='constant')


def _terminal(p, cycle):
    if not p.nvars or any(not c for c in p.clauses):
        return _constant(p, not p.clauses, cycle)
    triples = compact_sat_to_exact_one(p)
    formula = triples.target
    order = list(range(1, formula.nvars + 1))
    closed, layout = _port_graph(order, formula.clauses, mandatory=True)
    # The return arc is the only arc into the root and out of the terminal.
    # Deleting it forces the two endpoints, so no additional vertex is needed.
    seam = (layout['terminal'], 0)
    graph = closed if cycle else Graph(closed.nvertices, tuple(e for e in closed.edges if e != seam))

    def encode(bits):
        return _encode_ports(closed, layout, (None, *triples.encode(bits)))

    def decode(tour):
        rank = {v: i for i, v in enumerate(tour)}
        internal = tuple(rank[r[0]] < rank[r[-1]] for r in layout['rows'].values())
        return triples.decode(internal)

    return graph, encode, decode, dict(layout, strategy='terminal')


def sat_tour(p, *, source_id, target_id, components=True):
    """Construct a direct exact map. Both the choice of strategy and its sizes are public."""
    if not isinstance(p, CNF) or source_id not in ('sat', '3sat') or (source_id == '3sat' and not p.is_3cnf):
        raise ValueError('Expected SAT or width-at-most-three SAT.')
    if target_id not in (DHC, DHP):
        raise ValueError('Expected a directed Hamiltonian path or cycle.')
    cycle = target_id == DHC
    tables = component_tables(p) if components else None
    sizes = tour_size(p, tables, cycle)
    graph, forward, inverse, meta = (_terminal(p, cycle) if tables is None
                                     else _rings(p, tables, cycle))
    if graph.size != sizes:
        raise AssertionError('Hamiltonian size mismatch')
    out = graph if cycle else HamiltonianPath(graph)

    def encode(bits):
        if not p.accepts(bits):
            raise ValueError('Expected a satisfying assignment.')
        return forward(bits)

    def decode(tour):
        if not out.accepts(tour):
            raise ValueError('Expected a Hamiltonian witness.')
        bits = inverse(tour)
        if not p.accepts(bits) or forward(bits) != tuple(tour):
            raise AssertionError('Invalid Hamiltonian witness map')
        return bits

    return Reduction('sat_tour', source_id, target_id, p, out, 'bijective',
                     sizes, decode, encode, meta)
