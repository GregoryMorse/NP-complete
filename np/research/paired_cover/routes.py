"""Opt-in direct coverage and domination suffixes for a fixed bijective CNF prefix."""

from dataclasses import replace

from np.classic import signed_bits
from np.families.common import DomainSize
from np.families.domination import DominatingSet
from np.graphs import Graph
from np.model import CNF
from np.reductions import Reduction
from np.research.maxsat.clause_frontier import minimal_rows
from np.routing import certified_primitive
from np.set_cover import BoundedSetSystem, SetSize
from np.transforms.domination import sat_to_dominating
from .local_tables import component_tests

COVER = 'set-cover'
HITTING = 'hitting-set'
DOM = 'dominating-set'
TARGETS = (COVER, HITTING, DOM)


def supports(n, rows):
    """Literal supports, then the pairs which survived subsumption."""
    if () in rows:
        return ((),)
    forced = {abs(r[0]) for r in rows if len(r) == 1}
    return rows + tuple((-i, i) for i in range(1, n + 1) if i not in forced)


def paired(n, tests, endpoint):
    # First the false choices, then the true choices.
    columns = tuple(tuple(abs(x)-1 + n*(x > 0) for x in r) for r in tests)
    u, t = len(tests), 2*n
    if endpoint == COVER:
        sets = [[] for _ in range(t)]
        for j, r in enumerate(columns):
            for i in r:
                sets[i].append(j)
    else:
        sets = columns
        u, t = t, u
    target = BoundedSetSystem(u, tuple(tuple(r) for r in sets), n, endpoint)
    size = SetSize(u, t, sum(map(len, tests)), n, signed_bits((n,)))

    def forward(w, tag):
        bits = tuple(w) + ((bool(tag),) if len(w) < n else ())
        return tuple(not bit for bit in bits) + bits

    return target, size, forward


def graph(p, rows, strict, decision):
    """A minimum diamond block per input bit and one detached K2 for strict recovery."""
    stride = 3 if decision else 4
    order = stride*p.nvars + len(rows)
    if decision:
        edges = [(i+j, i+k) for i in range(0, 3*p.nvars, 3) for j, k in ((0, 1), (0, 2), (1, 2))]
        edges.extend((3*(abs(x)-1) + (x > 0), 3*p.nvars+j) for j, r in enumerate(rows) for x in r)
        target = DominatingSet(Graph(order, tuple(edges), False), p.nvars)
    else:
        base = sat_to_dominating(CNF(p.nvars, rows))
        target = base.target
    if strict:
        target = DominatingSet(Graph(order+2, (*target.graph.edges, (order, order+1)), False), p.nvars+1)
    n = order + 2*strict
    k = p.nvars + strict
    count = (3 if decision else 5)*p.nvars + sum(map(len, rows)) + strict
    size = DomainSize(tuple(sorted(dict(n_v=n, m_e=count,
                                        k=k, b_k=signed_bits((k,)), witness_bits=n,
                                        neighborhood='closed').items())))

    def forward(w, tag):
        if decision:
            return tuple(b for x in w for b in (not x, x, False)) + (False,) * len(rows)
        return base.encode(w) + ((tag == 0, tag == 1) if strict else ())

    return target, size, forward


def build(p, endpoint=COVER, *, source_id='sat', contract='exact', componentwise=False):
    if not isinstance(p, CNF) or source_id not in ('sat', '3sat') or (source_id == '3sat' and not p.is_3cnf):
        raise ValueError('expected a well-typed SAT or 3SAT prefix')
    if endpoint not in TARGETS or contract not in ('decision', 'exact', 'strict_division'):
        raise ValueError('unsupported endpoint or contract')
    strict = contract == 'strict_division'
    decision = contract == 'decision' and endpoint == DOM
    rows = minimal_rows(p)
    n = p.nvars + strict
    if endpoint == DOM:
        if componentwise:
            raise ValueError('component optimization is for coverage endpoints')
        target, size, forward = graph(p, rows, strict, decision)
    else:
        tests = component_tests(p.nvars, rows, strict) if componentwise else supports(n, rows)
        target, size, forward = paired(n, tests, endpoint)
    if size != target.size:
        raise AssertionError('destination dimensions disagree with closed form')

    def encode(w, digit):
        if type(digit) is not int or not 0 <= digit < 1 + strict or not p.accepts(w):
            raise ValueError('expected a satisfying assignment and valid tag')
        return forward(w, digit)

    def decode(y):
        if not target.accepts(y):
            raise ValueError('invalid target witness')
        if endpoint == DOM:
            stride = 3 if decision else 4
            w = tuple(y[stride*i+1] for i in range(p.nvars))
        else:
            w = tuple(y[n:n+p.nvars])
        return w, int(y[-1]) if strict else 0

    family = 'paired-components' if componentwise else 'paired'
    return Reduction(f'{family}-{source_id}-{endpoint}-{contract}', source_id, endpoint, p, target,
                     'decision_only' if decision else 'constant_factor' if strict else 'bijective', size,
                     lambda y: decode(y)[0], lambda w: encode(w, 0), {} if decision else dict(count_factor=1 + strict),
                     encode if strict else None, decode if strict else None)


def through_prefix(prefix, endpoint, *, contract='exact', componentwise=False):
    if prefix.counting != 'bijective' or prefix.encode is None:
        raise ValueError('the prefix must be bijective')
    suffix = build(prefix.target, endpoint, source_id=prefix.target_id, contract=contract,
                   componentwise=componentwise)

    def decode(y):
        w, d = suffix.decode_tagged(y)
        return prefix.decode(w), d

    return replace(suffix, id=f'{prefix.id}>{suffix.id}', source=prefix.source, source_id=prefix.source_id,
                   encode=lambda x: suffix.encode(prefix.encode(x)), decode=lambda y: prefix.decode(suffix.decode(y)),
                   encode_tagged=(lambda x, d: suffix.encode_tagged(prefix.encode(x), d)) if suffix.encode_tagged else None,
                   decode_tagged=decode if suffix.decode_tagged else None)


def consumers(data, catalogue):
    """Only registered paths with a verified form of the domination suffix."""
    entries = {item['id']: item for item in data['implementations']}
    expected = {
        'K25-dom-sat': ('sat', DOM, 'sat_to_dominating', dict(source_id='sat')),
        'K25-dom-3sat': ('3sat', DOM, 'sat_to_dominating', dict(source_id='3sat')),
        'K25-dom-cover': (DOM, COVER, 'dominating_to_cover', dict(compact=True)),
        'SC01-set-cover': (COVER, HITTING, 'set_duality', {}),
    }
    for key, signature in expected.items():
        entry = entries.get(key)
        if not entry or not certified_primitive(entry) or (
                entry['source'], entry['target'], entry['function'], entry.get('options', {})) != signature:
            return
    selected = set(data['frontier']['implemented_problem_ids'])
    tails = {DOM: [], COVER: ['K25-dom-cover'], HITTING: ['K25-dom-cover', 'SC01-set-cover']}
    for start in ('K25-dom-sat', 'K25-dom-3sat'):
        source = entries[start]['source']
        yield dict(id=start, source=source, target=DOM, prefix=[], suffix=[start])
        for route in catalogue['routes']:
            dst = route['target']
            if (dst not in tails or route['source'] not in selected or route['counting'] != 'bijective'
                    or route.get('status') != 'tested'):
                continue
            suffix = [start, *tails[dst]]
            if route['steps'][-len(suffix):] != suffix:
                continue
            path = route['steps'][:-len(suffix)]
            relation = route['source']
            for key in path:
                step = entries.get(key)
                if not step or not certified_primitive(step) or step['source'] != relation:
                    break
                relation = step['target']
            else:
                if relation == source:
                    yield dict(id=route['id'], source=route['source'], target=dst, prefix=path, suffix=suffix)
