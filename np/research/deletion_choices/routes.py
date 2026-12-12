"""Compress unused 3SAT variables in four graph-deletion reductions."""

from dataclasses import replace
from math import prod

from np.encodings.normalization import normalized_clauses
from np.families.deletions import GraphDeletion, KINDS
from np.graphs import Graph
from np.model import CNF
from np.reductions import Reduction
from np.routing import certified_primitive
from np.transforms.deletions import threecnf_to_deletion

FVS, DFVS, FAS, OCT = KINDS
CONTRACTS = ('decision', 'exact', 'strict_division')


def plan(a, kind, contract):
    """Radices of the detached components in increasing vertex order."""
    if type(a) is not int or a < 0 or kind not in KINDS or contract not in CONTRACTS:
        raise ValueError('invalid bit count, deletion kind or contract')
    if contract == 'decision':
        return (), 1
    directed = kind in (DFVS, FAS)
    if contract == 'strict_division':
        if not directed and a % 2 == 0:
            return (3,) + (4,)*(a//2), 3
        return plan(a+1, kind, 'exact')[0], 2
    if a % 2 == 0:
        return (4,)*(a//2), 1
    if directed or a == 1:
        return (4,)*(a//2) + (2,), 1
    return (4,)*(a//2-1) + (8,), 1


def block(r, kind):
    """Precisely the first r slots break every obstruction alone."""
    if kind not in KINDS or type(r) is not int or r < 2:
        raise ValueError('expected a deletion kind and at least two choices')
    directed = kind in (DFVS, FAS)
    path = [(i, i+1) for i in range(r-1)]
    if (kind == FVS and r == 2) or (kind == OCT and r % 2 == 0):
        return Graph(r+2, (*path, (0, r), (r-1, r), (0, r+1), (r-1, r+1)), False)
    return Graph(r, (*path, (r-1, 0)), directed)


def dimensions(n, rows, kind, radices):
    if () in rows:
        return 0, 0, -1
    u, b, t = (sum(len(row) == j for row in rows) for j in (1, 2, 3))
    v, m, k = 2*n+u+3*b+7*t, n+u+9*b+42*t, n+2*b+6*t
    if kind == DFVS:
        m *= 2
    elif kind == FAS:
        v, m = 2*v, v+2*m
    else:
        v, m = v+m, 3*m
    extra = sum((kind == FVS and r == 2) or (kind == OCT and r % 2 == 0) for r in radices)
    return v+sum(radices)+2*extra, m+sum(radices)+3*extra, k+len(radices)


def build(p, kind, *, contract='exact'):
    if not isinstance(p, CNF) or not p.is_3cnf:
        raise ValueError('expected a 3SAT source')
    rows = normalized_clauses(p)
    used = sorted({abs(x) for row in rows for x in row})
    ids = {x: j for j, x in enumerate(used, 1)}
    free = [x for x in range(1, p.nvars+1) if x not in ids]
    kernel = CNF(len(ids), tuple(tuple(ids[x] if x > 0 else -ids[-x] for x in row) for row in rows))
    radices, factor = plan(len(free), kind, contract)
    if () in rows:
        radices = ()
    elif contract != 'decision' and prod(radices) != factor << len(free):
        raise AssertionError('radix product does not match the witness inventory')
    base = threecnf_to_deletion(kernel, target_id=kind)
    n = base.target.graph.nvertices
    edges = list(base.target.graph.edges)
    widths = []
    for r in radices:
        part = block(r, kind)
        edges.extend((n+i, n+j) for i, j in part.edges)
        widths.append(len(part.edges) if kind == FAS else part.nvertices)
        n += part.nvertices
    q = GraphDeletion(Graph(n, tuple(edges), base.target.graph.directed),
                      base.target.threshold+len(radices), kind)
    if (n, len(q.graph.edges), q.threshold) != dimensions(len(ids), rows, kind, radices):
        raise AssertionError('size map failed')
    decision = contract == 'decision'
    strict = contract == 'strict_division'

    def forward(w, tag):
        if type(tag) is not int or not 0 <= tag < factor or not p.accepts(w):
            raise ValueError('expected an accepted source and valid tag')
        word = list(base.encode(tuple(w[x-1] for x in used)))
        rank = 0 if decision else (tag << len(free)) + sum(w[x-1] << i for i, x in enumerate(free))
        for r, width in zip(radices, widths, strict=True):
            rank, digit = divmod(rank, r)
            word.extend(i == digit for i in range(width))
        return tuple(word)

    def back(y):
        if not q.accepts(y):
            raise ValueError('invalid deletion witness')
        j = base.target.slots
        core = base.decode(y[:j])
        word = [False]*p.nvars
        for x, bit in zip(used, core, strict=True):
            word[x-1] = bit
        rank, place = 0, 1
        for r, width in zip(radices, widths, strict=True):
            rank += place*y[j:j+r].index(True)
            place *= r
            j += width
        for i, x in enumerate(free):
            word[x-1] = bool((rank >> i) & 1)
        return tuple(word), rank >> len(free)

    info = dict(radices=radices, unused=len(free))
    if not decision:
        info['count_factor'] = factor
    return Reduction(f'choices-3sat-{kind}-{contract}', '3sat', kind, p, q,
                     'decision_only' if decision else 'constant_factor' if strict else 'bijective',
                     q.size, lambda y: back(y)[0], lambda w: forward(w, 0), info,
                     forward if strict else None, back if strict else None)


def counting_frontier(p, kind):
    """Retain a strict alternative only for a saving in graph size."""
    exact = build(p, kind)
    yield exact
    if kind == FVS and exact.metadata['radices'] == (2,):
        yield build(p, kind, contract='strict_division')


def through_prefix(prefix, kind, *, contract='exact'):
    if prefix.target_id != '3sat' or prefix.counting != 'bijective' or prefix.encode is None:
        raise ValueError('expected a bijective 3SAT prefix')
    suffix = build(prefix.target, kind, contract=contract)

    def back(y):
        w, tag = suffix.decode_tagged(y)
        return prefix.decode(w), tag

    return replace(suffix, id=f'{prefix.id}>{suffix.id}', source=prefix.source, source_id=prefix.source_id,
                   encode=lambda x: suffix.encode(prefix.encode(x)), decode=lambda y: prefix.decode(suffix.decode(y)),
                   encode_tagged=(lambda x, d: suffix.encode_tagged(prefix.encode(x), d)) if suffix.encode_tagged else None,
                   decode_tagged=back if suffix.decode_tagged else None)


def consumers(data, catalogue):
    entries = {item['id']: item for item in data['implementations']}
    selected = set(data['frontier']['implemented_problem_ids'])
    tails = {}
    for kind in KINDS:
        key = 'GD02-' + kind
        step = entries.get(key)
        if not step or not certified_primitive(step) or (
                step['source'], step['target'], step['function'], step.get('options', {})) != (
                '3sat', kind, 'threecnf_to_deletion', dict(target_id=kind)):
            continue
        tails[kind] = key
        yield dict(id=key, source='3sat', target=kind, prefix=[], suffix=[key])
    for row in catalogue['routes']:
        if (row['source'] not in selected or row['target'] not in tails or row['counting'] != 'bijective'
                or row.get('status') != 'tested' or row['steps'][-1:] != [tails[row['target']]]):
            continue
        path = row['steps'][:-1]
        relation = row['source']
        for key in path:
            step = entries.get(key)
            if not step or not certified_primitive(step) or step['source'] != relation:
                break
            relation = step['target']
        else:
            if relation == '3sat':
                yield dict(id=row['id'], source=row['source'], target=row['target'],
                           prefix=path, suffix=row['steps'][-1:])
