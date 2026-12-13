"""Running OR on colors 1 and 2, with Boolean literal ports on 0 and 1."""

from itertools import permutations

from np.families.color_lists import Precoloring3
from np.families.coloring import Coloring
from np.graphs import Graph
from np.model import CNF
from np.reductions import Reduction
from np.research import bijective_context
from np.routing import build_path, certified_primitive, certified_recoverable
from np.transforms.graph_maps import precoloring_to_lists

PRE = 'precoloring-extension-3'
LISTS = 'list-3-coloring'
RAW = ('3-coloring', 'graph-coloring')
NORMALIZED = tuple('normalized-'+t for t in RAW)
CONTRACTS = ('decision', 'exact', 'strict_division')
TAGS = tuple(permutations(range(3)))


def consumers(data, catalogue):
    specs = {f'GM01-{s}': (s, PRE, 'sat_to_precoloring', dict(source_id=s)) for s in ('sat', '3sat')}
    return bijective_context.consumers(data, catalogue, specs, {'GM02': (PRE, LISTS, 'precoloring_to_lists', {})})


def raw_consumers(data, catalogue):
    """Only labelled palette suffixes after a sequence of bijections."""
    entries = {item['id']: item for item in data['implementations']}
    chosen = set(data['frontier']['implemented_problem_ids'])
    terminal = {}
    for s in ('sat', '3sat'):
        for t in RAW:
            key = f'K25-color-{s}-{t}'
            item = entries.get(key)
            if (s in chosen and t in chosen and item and certified_recoverable(item)
                    and item['counting'] == 'constant_factor'
                    and (item['source'], item['target'], item['function'], item.get('options')) ==
                    (s, t, 'sat_to_coloring', dict(source_id=s, target_id=t))):
                terminal[key] = s, t
                yield dict(id=key, source=s, target=t, prefix=[], suffix=[key])
    for row in catalogue['routes']:
        path = row['steps']
        if (row['source'] not in chosen or not path or path[-1] not in terminal
                or row['counting'] != 'constant_factor' or row.get('status') != 'tested'):
            continue
        node = row['source']
        for key in path[:-1]:
            step = entries.get(key)
            if not step or not certified_primitive(step) or step['source'] != node:
                break
            node = step['target']
        else:
            if (node, row['target']) == terminal[path[-1]]:
                yield dict(id=row['id'], source=row['source'], target=row['target'],
                           prefix=path[:-1], suffix=[path[-1]])


def through_prefix(prefix, target_id, **options):
    r = build(prefix.target, target_id, source_id=prefix.target_id, **options)
    return bijective_context.surround(prefix, r, build_path(target_id, (), r.target))


def ports(p):
    """Read the complement of the first literal. Choose phases for the resulting tape."""
    tape = [(-a, *rest) for a, *rest in p.clauses]
    signed = {x for row in tape for x in row}
    negative = {-x for x in signed if x < 0}
    return tape, negative-signed, tuple(sorted(negative & signed))


def dimensions(p, target_id, *, strict=False):
    """Vertices, distinct edges and fixed colors. The triangle has no precolors."""
    triangle = target_id in RAW + NORMALIZED
    if () in p.clauses:
        return (4, 6, 0) if triangle else (2, 1, 2)
    tape, _, mixed = ports(p)
    gates = sum(len(row)-1 for row in tape)
    # The last update already compares its new state to its own input.
    # An equal terminal port repeats exactly that edge. Units share their pin.
    checks = sum(row[0] != row[-1] for row in tape) + len({row[0] for row in tape if len(row) == 1})
    n = p.nvars + len(mixed) + 2*gates
    m = p.nvars + 2*len(mixed) + 5*gates + checks
    if triangle:
        return n+3, m+3, 0
    fixed = int(p.nvars > 0) + int(bool(tape)) + int(gates > 0)
    return n+fixed+int(strict), m, fixed


def path_graph(p, triangle, spare):
    if () in p.clauses:
        if triangle:
            return Graph(4, ((0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3)), False), (), None, None
        return Graph(2, ((0, 1),), False), ((0, 0), (1, 0)), None, None
    tape, flips, mixed = ports(p)
    edges = [(0, 1), (0, 2), (1, 2)] if triangle else []
    edges.extend((2, 3+i) for i in range(p.nvars))
    cursor = 3+p.nvars
    other = {}
    for i in mixed:
        other[i] = cursor
        edges.extend(((2, cursor), (2+i, cursor)))
        cursor += 1

    def wire(lit):
        i = abs(lit)
        return 2+i if (lit > 0) != (i in flips) else other[i]

    steps = []
    for head, *rest in tape:
        state = 1
        for lit in rest:
            x = wire(lit)
            steps.append((state, x))
            edges.extend(((state, cursor), (x, cursor), (x, cursor+1),
                          (0, cursor+1), (cursor, cursor+1)))
            state = cursor+1
            cursor += 2
        edges.append((state, wire(head)))
    used = {u for e in edges for u in e if u < 3}
    kept = tuple(sorted(used)) + tuple(range(3, cursor+int(spare)))
    rank = {v: i for i, v in enumerate(kept)}
    graph = Graph(len(kept), tuple((rank[a], rank[b]) for a, b in edges), False)
    fixed = () if triangle else tuple((rank[i], i) for i in sorted(used))

    def encode(w, tag):
        values = [0, 1, 2]+[int(v != (i in flips)) for i, v in enumerate(w, 1)]
        values.extend(1-values[2+i] for i in mixed)
        for previous, x in steps:
            a, b = values[previous], values[x]
            values.extend((0 if b else 3-a, 2 if b else a))
        if spare:
            values.append(tag)
        return tuple(values[v] for v in kept)

    def decode(y):
        return tuple(bool(y[rank[2+i]]) != (i in flips) for i in range(1, p.nvars+1))

    return graph, fixed, encode, decode


def build(p, target_id=PRE, *, contract='exact', source_id='sat'):
    if not isinstance(p, CNF) or source_id not in ('sat', '3sat') or (source_id == '3sat' and not p.is_3cnf):
        raise ValueError('expected a CNF matching the source relation')
    if target_id not in (PRE, LISTS, *RAW, *NORMALIZED) or contract not in CONTRACTS:
        raise ValueError('unknown coloring relation or counting contract')
    raw = target_id in RAW
    triangle = raw or target_id in NORMALIZED
    if raw and contract == 'exact':
        raise ValueError('use a normalized target for exact palette counts')
    if target_id in NORMALIZED and contract == 'strict_division':
        raise ValueError('use a labelled target for palette division')
    spare = not triangle and contract == 'strict_division'
    factor = 6 if raw else 3 if spare else 1
    graph, fixed, encode, decode = path_graph(p, triangle, spare)
    if (graph.nvertices, len(graph.edges), len(fixed)) != dimensions(p, target_id, strict=spare):
        raise AssertionError('color path dimensions')
    if triangle:
        q = Coloring(graph, 3, (), target_id)
    else:
        pre = Precoloring3(graph, fixed)
        q = pre if target_id == PRE else precoloring_to_lists(pre).target

    def forward(w, tag):
        if not p.accepts(w) or type(tag) is not int or not 0 <= tag < factor:
            raise ValueError('invalid assignment or tag')
        z = encode(w, tag)
        return tuple(TAGS[tag][c] for c in z) if raw else z

    def back(y):
        if not q.accepts(y):
            raise ValueError('invalid coloring')
        if raw:
            tag = TAGS.index(y[:3])
            return decode(tuple(TAGS[tag].index(c) for c in y)), tag
        return decode(y), y[-1] if spare else 0

    return Reduction(f'color-path-{target_id}-{contract}', source_id, target_id, p, q,
                     'constant_factor' if factor > 1 else 'bijective', q.size,
                     lambda y: back(y)[0], lambda w: forward(w, 0),
                     dict(count_factor=factor), forward if factor > 1 else None, back if factor > 1 else None)
