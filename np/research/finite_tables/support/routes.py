"""Close overlapping positive tables under semijoins and discard vacuous predicates."""

from collections import defaultdict, deque
from dataclasses import dataclass
from math import prod
from operator import itemgetter

from np.families.csp import FiniteCSP
from np.families.graph_maps import KINDS
from np.reductions import Reduction
from np.research import bijective_context
from np.routing import build_path

CONTRACTS = ('decision', 'exact', 'strict_division')
TARGETS = ('binary-csp', 'finite-csp')


def consumers(data, catalogue):
    specs = {f'GM06-{s}': (s, 'binary-csp', 'graph_map_to_csp', {}) for s in KINDS}
    specs.update({f'GM04-{s}': (s, 'binary-csp', 'lists_to_csp', dict(source_id=s))
                  for s in ('precoloring-extension-3', 'list-3-coloring')})
    specs.update({f'C06-{s}': (s, 'finite-csp', 'sat_to_csp', dict(source_id=s)) for s in ('sat', '3sat')})
    adapters = {'C07': ('finite-csp', 'binary-csp', 'csp_to_binary', {}),
                'C08': ('binary-csp', 'finite-csp', 'binary_to_csp', {})}
    yield from bijective_context.consumers(data, catalogue, specs, adapters)
    yield from bijective_context.consumers(data, {'routes': ()}, adapters, {})


def identities(data):
    for t in TARGETS:
        if t in data['frontier']['implemented_problem_ids']:
            yield dict(id='identity:'+t, source=t, target=t, prefix=[], suffix=[])


def _overlaps(tables):
    # Gather shared coordinates once per pair. itemgetter returns the
    # same type on both sides, including the single-coordinate case.
    seen = defaultdict(list)
    adjacent = [[] for _ in tables]
    for i, (scope, _) in enumerate(tables):
        shared = defaultdict(list)
        for k, v in enumerate(scope):
            for j, l in seen[v]:
                shared[j].append((k, l))
            seen[v].append((i, k))
        for j, ports in shared.items():
            left, right = (itemgetter(*side) for side in zip(*ports))
            adjacent[i].append((j, left, right))
            adjacent[j].append((i, right, left))
    return adjacent


def closure(p):
    """Greatest set of rows with a joint support on each overlap."""
    rows = [r for _, r in p.tables]
    empty = ((),) * len(rows)
    if not all(rows):
        return empty
    adjacent = _overlaps(p.tables)
    todo = deque(range(len(rows)))
    pending = set(todo)
    while todo:
        i = todo.popleft()
        pending.remove(i)
        for j, key, other in adjacent[i]:
            matches = set(map(key, rows[i]))
            reduced = tuple(r for r in rows[j] if other(r) in matches)
            if not reduced:
                # An empty relation also has no support on disjoint scopes.
                return empty
            if len(reduced) < len(rows[j]):
                rows[j] = reduced
                if j not in pending:
                    pending.add(j)
                    todo.append(j)
    return tuple(rows)


@dataclass(frozen=True)
class Plan:
    live: tuple
    domains: tuple
    retained: tuple

    def dimensions(self, p, tag=False):
        widths = [len(p.tables[i][0]) for i in self.retained]
        counts = [len(self.live[i]) for i in self.retained]
        return (len(self.domains)+int(tag), sum(map(len, self.domains))+2*int(tag),
                len(widths), sum(widths), sum(counts), sum(k*r for k, r in zip(widths, counts)))


def plan(p):
    if not isinstance(p, FiniteCSP):
        raise ValueError('expected positive tables')
    live = closure(p)
    domains = list(map(set, p.domains))
    for (scope, _), kept in zip(p.tables, live, strict=True):
        for j, v in enumerate(scope):
            domains[v].intersection_update(row[j] for row in kept)
    retained = []
    for i, (scope, original) in enumerate(p.tables):
        # Test the original predicate on the remaining product. A semijoin
        # can punch holes in a redundant full table.
        full = prod(len(domains[v]) for v in scope)
        hits = sum(all(a in domains[v] for a, v in zip(row, scope)) for row in original)
        if hits != full:
            retained.append(i)
    return Plan(live, tuple(tuple(sorted(d)) for d in domains), tuple(retained))


def vector(q):
    v = q.parameters
    return tuple(v[k] for k in ('n', 'D', 'c', 'I', 'T', 'table_entries'))


def build(p, *, contract='exact'):
    if contract not in CONTRACTS:
        raise ValueError('unknown counting contract')
    layout = plan(p)
    strict = contract == 'strict_division'
    domains = layout.domains + (((0, 1),) if strict else ())
    tables = tuple((p.tables[i][0], layout.live[i]) for i in layout.retained)
    q = FiniteCSP(domains, tables, p.kind)
    if layout.dimensions(p, strict) != vector(q):
        raise AssertionError('table size mismatch')

    def encode(x, tag):
        if not p.accepts(x) or type(tag) is not int or not 0 <= tag <= int(strict):
            raise ValueError('invalid table assignment or tag')
        return x+(tag,) if strict else x

    def decode(y):
        if not q.accepts(y):
            raise ValueError('invalid output assignment')
        return (y[:-1], y[-1]) if strict else (y, 0)

    return Reduction('semijoin-support', p.kind, p.kind, p, q,
                     'constant_factor' if strict else 'bijective', q.size,
                     lambda y: decode(y)[0], lambda x: encode(x, 0),
                     dict(count_factor=2) if strict else None,
                     encode if strict else None, decode if strict else None)


def through_prefix(prefix, *, contract='exact'):
    r = build(prefix.target, contract=contract)
    return bijective_context.surround(prefix, r, build_path(r.target_id, (), r.target))


def route(row, source, *, contract='exact'):
    return through_prefix(build_path(row['source'], row['prefix']+row['suffix'], source),
                          contract=contract)
