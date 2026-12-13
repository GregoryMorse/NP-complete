"""Anchor-free CSP maps. Ordered layers are identified by strict increase."""

from dataclasses import dataclass
from itertools import accumulate, product

from np.families.csp import FiniteCSP
from np.families.graph_maps import GraphMapping, KINDS
from np.graphs import Graph
from np.reductions import Reduction
from np.research import bijective_context
from np.routing import build_path
from np.transforms.graph_maps import _active_view, _assignment_entries, _locally_false

CONTRACTS = ('decision', 'exact', 'strict_division')


def consumers(data, catalogue):
    specs = {f'GM05E-{s}-{t}': (s, t, 'csp_to_typed_map', dict(source_id=s, target_id=t))
             for s in ('binary-csp', 'finite-csp') for t in KINDS}
    return bijective_context.consumers(data, catalogue, specs, {})


def through_prefix(prefix, target_id, **options):
    r = build(prefix.target, target_id, **options)
    return bijective_context.surround(prefix, r, build_path(target_id, (), r.target))


@dataclass(frozen=True)
class Plan:
    sizes: tuple
    # (left, right, number of compatible pairs, table column or None)
    links: tuple
    impossible: bool = False

    def dimensions(self, duplicate=None):
        """Both graph orders and arc counts, including the two degenerate branches."""
        if self.impossible:
            return 1, 0, 0, 0
        if not self.sizes and duplicate is not None:
            return 1, 0, 2, 0
        vertices = sum(self.sizes) + (0 if duplicate is None else self.sizes[duplicate])
        arcs = sum(w*(1 + int(duplicate in (i, j))) for i, j, w, _ in self.links)
        return len(self.sizes), len(self.links), vertices, arcs

    def frontier(self):
        """Nondominated layer indices for strict division, retaining cost ties."""
        if not self.sizes:
            return (None,) if self.impossible else (0,)
        degrees = [0]*len(self.sizes)
        for i, j, w, _ in self.links:
            degrees[i] += w
            degrees[j] += w
        costs = sorted((v, degrees[i], i) for i, v in enumerate(self.sizes))
        best, keep = None, []
        for v, e, i in costs:
            if best is None or e < best[1] or best == (v, e):
                keep.append(i)
                best = (v, e)
        return tuple(keep)


def plan(p):
    if not isinstance(p, FiniteCSP):
        raise ValueError('expected a finite CSP')
    if _locally_false(p):
        return Plan((), (), True)
    core = _active_view(p)
    n = len(core.domains)
    sizes = tuple(map(len, core.domains)) + tuple(len(rows) for _, rows in core.tables)
    edges = {(v, j): (len(rows), col) for j, (scope, rows) in enumerate(core.tables, n)
             for col, v in enumerate(scope)}
    for i in range(len(sizes)-1):
        edges.setdefault((i, i+1), (sizes[i]*sizes[i+1], None))
    return Plan(sizes, tuple((i, j, w, col) for (i, j), (w, col) in edges.items()))


def vector(q):
    return q.pattern.nvertices, len(q.pattern.edges), q.host.nvertices, len(q.host.edges)


def build(p, target_id=KINDS[0], *, contract='exact', layer=None):
    if contract not in CONTRACTS or target_id not in KINDS:
        raise ValueError('unknown contract or graph mapping problem')
    spec = plan(p)
    strict = contract == 'strict_division'
    if layer is not None and (not strict or type(layer) is not int or
                              not 0 <= layer < len(spec.sizes)):
        raise ValueError('select a real layer only for strict division')
    if strict and layer is None:
        layer = spec.frontier()[0]
    shape = spec.dimensions(layer)
    core = _active_view(p)
    n = len(core.domains)
    copies = tuple(1 + int(i == layer) for i in range(len(spec.sizes)))
    offsets = tuple(accumulate((b*m for b, m in zip(spec.sizes, copies)), initial=0))

    def block(i):
        return range(offsets[i], offsets[i+1])

    def arcs():
        index = [{a: j for j, a in enumerate(d)} for d in core.domains]
        for i, j, _, col in spec.links:
            if col is None:
                yield from product(block(i), block(j))
            else:
                for r, row in enumerate(core.tables[j-n][1]):
                    left = offsets[i]+copies[i]*index[i][row[col]]
                    right = offsets[j]+copies[j]*r
                    yield from product(range(left, left+copies[i]), range(right, right+copies[j]))

    q = GraphMapping(Graph(shape[0], tuple((i, j) for i, j, _, _ in spec.links), True),
                     Graph(shape[2], tuple(arcs()), True), target_id)
    if vector(q) != shape:
        raise AssertionError('layer size mismatch')

    def forward(w, tag):
        if not p.accepts(w) or type(tag) is not int or not 0 <= tag <= int(strict):
            raise ValueError('invalid assignment or tag')
        if not spec.sizes:
            return (tag,) if strict else ()
        return tuple(offsets[i]+copies[i]*v+(tag if i == layer else 0)
                     for i, v in enumerate(_assignment_entries(core, w)))

    def back(y):
        if not q.accepts(y):
            raise ValueError('invalid graph map')
        if not spec.sizes:
            return (), y[0] if strict else 0
        w = tuple(p.domains[i][(y[i]-offsets[i])//copies[i]] for i in range(n))
        return w, (y[layer]-offsets[layer]) % 2 if strict else 0

    return Reduction(f'layered-map-{contract}', p.kind, target_id, p, q,
                     'constant_factor' if strict else 'bijective', q.size,
                     lambda y: back(y)[0], lambda w: forward(w, 0),
                     dict(count_factor=1+int(strict), layer=layer),
                     forward if strict else None, back if strict else None)
