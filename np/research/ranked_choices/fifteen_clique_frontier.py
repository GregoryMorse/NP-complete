"""Physical vertex and edge frontiers for guarded clique targets."""

from bisect import bisect_left
from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations
from math import isqrt

from np.classic import ExactCover, VertexSubset
from np.families.set_matching import SetPacking, ThreeMatching
from np.graphs import Graph
from np.reductions import Reduction

from . import fifteen, fifteen_subset
from ..long_walks import complete_rank, ranked_fifteen


@dataclass(frozen=True)
class Core:
    n: int
    edges: tuple
    histogram: tuple


@dataclass(frozen=True)
class Layout:
    target: VertexSubset
    factor: int
    reference: bool = False


def _adjacency(n, edges):
    rows = [0]*n
    for u, v in edges:
        rows[u] |= 1 << v
        rows[v] |= 1 << u
    return rows


def _connected(rows):
    pending = 1
    reached = 0
    while pending:
        bit = pending & -pending
        reached |= bit
        pending = (pending | rows[bit.bit_length()-1]) & ~reached
    return reached.bit_count() == len(rows)


def _histogram(rows):
    """Count cliques of size at least two by their increasing vertex lists."""
    counts = [0]*(len(rows)+1)
    work = [((1 << len(rows))-1,0)]
    while work:
        remaining, size = work.pop()
        if size >= 2:
            counts[size] += 1
        while remaining:
            bit = remaining & -remaining
            remaining ^= bit
            work.append((remaining & rows[bit.bit_length()-1], size+1))
    return tuple(counts)


@lru_cache(maxsize=4)
def _connected_cores(max_vertices, max_edges):
    catalog = {}
    for n in range(2,min(max_vertices,max_edges+1)+1):
        complete = tuple(combinations(range(n),2))
        for m in range(n-1,min(len(complete),max_edges)+1):
            for edges in combinations(complete,m):
                rows = _adjacency(n,edges)
                if _connected(rows):
                    hist = _histogram(rows)
                    catalog.setdefault((n,m,hist),Core(n,edges,hist))
    return tuple(catalog.values())


def _cores(max_vertices, max_edges):
    """Form multisets of connected component signatures without label permutations."""
    parts = _connected_cores(max_vertices,max_edges)
    root = Core(0,(),(0,))

    def extend(core, start):
        yield core
        available_edges = max_edges-len(core.edges)
        available_vertices = max_vertices-core.n
        for i in range(start,len(parts)):
            part = parts[i]
            if len(part.edges) <= available_edges and part.n <= available_vertices:
                n = core.n+part.n
                edges = core.edges+tuple((a+core.n,b+core.n) for a,b in part.edges)
                counts = [0]*(n+1)
                for histogram in (core.histogram,part.histogram):
                    for j, count in enumerate(histogram):
                        counts[j] += count
                yield from extend(Core(n,edges,tuple(counts)),i)

    yield from extend(root,0)


def _candidates(core, q, strict):
    count = 0
    for k in range(core.n,1,-1):
        count += core.histogram[k]
        factor, rest = divmod(count,q)
        if not rest and (factor>1 if strict else factor==1):
            yield core.n,k,factor
    nontrivial = count
    for k in (0,1):
        constant = nontrivial+1-k
        total = core.n+constant
        factor = max(2,(total+q-1)//q) if strict else 1
        n = q*factor-constant
        if n >= core.n:
            yield n,k,factor


def _coordinates(m):
    n = (1+isqrt(1+8*m))//2
    return n,m-n*(n-1)//2


def _colex_core(n,excess):
    return tuple(combinations(range(n),2))+tuple((i,n) for i in range(excess))


def _capacity(a,r):
    return (1 << a)+(1 << r)-a-2


def _colex_layouts(required, factor, max_vertices, last_edge):
    """Construct the sparse points whose colex cores fit the padded order."""
    first = bisect_left(range(last_edge+1),required-max_vertices-1,
                        key=lambda m: _capacity(*_coordinates(m)))
    for m in range(first,last_edge+1):
        a,r = _coordinates(m)
        n = required-_capacity(a,r)-1
        yield Layout(VertexSubset(Graph(n,_colex_core(a,r),False),0,'clique'),factor)


def _thirty_frontier(b, strict, max_vertices, max_edges):
    """Share the exact count-30 and strict count-15 frontiers."""
    factor = 2 if strict else 1
    yield from _colex_layouts(30,factor,max_vertices,min(9,max_edges))
    if max_edges>=10 and max_vertices>=10:
        edges = _colex_core(4,3)+((5,6),)
        yield Layout(VertexSubset(Graph(10,edges,False),0,'clique'),factor)
    if max_edges>=11 and max_vertices>=8:
        edges = _colex_core(4,3)+((0,5),(1,5))
        yield Layout(VertexSubset(Graph(8,edges,False),0,'clique'),factor)
    if max_edges>=12 and max_vertices>=6:
        contract = 'strict_division' if strict else 'exact'
        target, factor, _, _ = fifteen_subset.codec(b,kind='clique',layout='order',contract=contract)
        yield Layout(target,factor,True)


def _sixty_frontier(strict, max_vertices, max_edges):
    """Share the exact count-60 and strict count-30 frontiers."""
    factor = 2 if strict else 1
    yield from _colex_layouts(60,factor,max_vertices,min(14,max_edges))
    if max_edges>=15 and max_vertices>=17:
        edges = _colex_core(5,4)+((6,7),)
        yield Layout(VertexSubset(Graph(17,edges,False),0,'clique'),factor)
    if max_edges>=16 and max_vertices>=15:
        edges = _colex_core(5,4)+((0,6),(1,6))
        yield Layout(VertexSubset(Graph(15,edges,False),0,'clique'),factor)
    if max_edges>=17 and max_vertices>=7:
        yield Layout(VertexSubset(Graph(7,_colex_core(6,2),False),2,'clique'),factor)


def _colex_representatives(required, factor, vertex_limit, max_edges, minimum_order, *, first_edge=0):
    """Settle edges whose universal order bound a colex graph attains."""
    proved = {}
    unresolved = set()
    for m in range(first_edge,max_edges+1):
        a,r = _coordinates(m)
        count = _capacity(a,r)
        core_order = a+bool(r)
        order = required-count-1
        if order>vertex_limit:
            continue
        if order>=core_order:
            target = VertexSubset(Graph(order,_colex_core(a,r),False),0,'clique')
            proved[m] = Layout(target,factor)
        elif count==required and core_order==minimum_order and core_order<=vertex_limit:
            target = VertexSubset(Graph(core_order,_colex_core(a,r),False),2,'clique')
            proved[m] = Layout(target,factor)
        else:
            unresolved.add(m)
    return proved,unresolved


def layouts(b, max_vertices, max_edges, *, strict=False):
    """Return one representative per Pareto point inside both search budgets."""
    if b<0 or max_vertices<0 or max_edges<0:
        raise ValueError('exponent and search budgets must be nonnegative')
    if max_vertices<b+4+strict:
        return ()
    exponent = b+strict
    factor = 2 if strict else 1
    q = 15 << b
    vertex_limit = min(max_vertices,q*factor-1)
    # Below the edge count of K_(exponent+4), padding attains every order bound.
    sparse_limit = (exponent+4)*(exponent+3)//2-1
    if max_edges<=sparse_limit:
        return tuple(reversed(tuple(_colex_layouts(q*factor,factor,vertex_limit,max_edges))))
    if exponent==1:
        return tuple(reversed(tuple(_thirty_frontier(b,strict,max_vertices,max_edges))))
    if exponent==2:
        return tuple(reversed(tuple(_sixty_frontier(strict,max_vertices,max_edges))))
    contract = 'strict_division' if strict else 'exact'
    boundary = fifteen_subset._boundary(exponent)
    n0 = exponent+(5 if boundary is None else 4)
    m0 = n0*(n0-1)//2-(3 if boundary is None else 0)
    if vertex_limit<n0:
        return ()
    best = {}
    if m0 <= max_edges:
        reference, _, _, _ = fifteen_subset.codec(b,kind='clique',layout='order',contract=contract)
        best[m0] = Layout(reference,factor,True)
        max_edges = m0-1
    max_edges = min(max_edges,vertex_limit*(vertex_limit-1)//2)
    sparse = _colex_layouts(q*factor,factor,vertex_limit,sparse_limit)
    if boundary is not None:
        return (*best.values(),*reversed(tuple(sparse)))
    best.update((len(point.target.graph.edges),point) for point in sparse)
    proved, unresolved = _colex_representatives(q*factor,factor,vertex_limit,max_edges,n0,
                                                first_edge=sparse_limit+1)
    best.update(proved)
    if unresolved:
        largest = max(unresolved)
        for core in _cores(min(vertex_limit,2*largest),largest):
            m = len(core.edges)
            if m not in unresolved:
                continue
            for n,k,divisor in _candidates(core,q,strict):
                if n<=vertex_limit and (m not in best or n<best[m].target.graph.nvertices):
                    best[m] = Layout(VertexSubset(Graph(n,core.edges,False),k,'clique'),divisor)
    answer = []
    smallest = vertex_limit+1
    for m in sorted(best):
        point = best[m]
        if point.target.graph.nvertices<smallest:
            smallest = point.target.graph.nvertices
            answer.append(point)
    return tuple(reversed(answer))


def _codec(target):
    """Index the empty set and singletons separately from edge-supported cliques."""
    n, k = target.graph.nvertices,target.threshold
    extra_empty = int(k<=0)
    extra_singletons = n if k<=1 else 0
    offset = extra_empty+extra_singletons
    # Core labels are a prefix. Isolate padding is never enumerated.
    core_order = max((v+1 for _,v in target.graph.edges),default=0)
    rows = _adjacency(core_order,target.graph.edges)
    required = max(k,2)
    universe = (1 << core_order)-1

    @lru_cache(maxsize=16384)
    def count(pool, need):
        if pool.bit_count()<need:
            return 0
        if not pool:
            return 1
        bit = 1 << (pool.bit_length()-1)
        rest = pool ^ bit
        return count(rest,need)+count(rest & rows[bit.bit_length()-1],max(0,need-1))

    def unrank(index):
        if index < offset:
            mask = 1 << (index-extra_empty) if index>=extra_empty else 0
        else:
            index -= offset
            mask = 0
            pool, need = universe,required
            while pool:
                bit = 1 << (pool.bit_length()-1)
                pool ^= bit
                skipped = count(pool,need)
                if index>=skipped:
                    index -= skipped
                    pool &= rows[bit.bit_length()-1]
                    mask |= bit
                    need = max(0,need-1)
        return tuple(bool(mask >> i & 1) for i in range(n))

    def rank(word):
        mask = sum(1 << i for i,take in enumerate(word) if take)
        if mask.bit_count()<2:
            return extra_empty+mask.bit_length()-1 if mask else 0
        index, pool, need = offset,universe,required
        while pool:
            bit = 1 << (pool.bit_length()-1)
            pool ^= bit
            if mask & bit:
                index += count(pool,need)
                pool &= rows[bit.bit_length()-1]
                need = max(0,need-1)
        return index

    return unrank,rank


def build(source, *, max_vertices, max_edges, contract='exact'):
    """Compile the selected size points as counted reductions on ranked sources."""
    if contract not in ('exact','strict_division'):
        raise ValueError('expected an exact or strict-division counting contract')
    if isinstance(source,(ExactCover,VertexSubset,SetPacking,ThreeMatching)):
        source_id, plan, negate = fifteen.analyze(source)

        def orient(word):
            return tuple(not bit for bit in word) if negate else word

        q = plan.count
        rank = lambda w: plan.rank(orient(w))
        unrank = lambda i: orient(plan.unrank(i))
    else:
        source_id, walk = ranked_fifteen._walk_view(source)
        q = complete_rank.count(walk)
        rank = lambda w: complete_rank._rank(walk,w)
        unrank = lambda i: complete_rank._unrank(walk,i)
    b = ranked_fifteen.exponent(q)
    strict = contract == 'strict_division'
    return tuple(_reduce(source,source_id,rank,unrank,layout,contract)
                 for layout in layouts(b,max_vertices,max_edges,strict=strict))


def _reduce(source, source_id, rank, unrank, point, contract):
    target, d = point.target,point.factor
    if point.reference:
        return fifteen_subset.build(source,kind='clique',layout='order',contract=contract)
    encode_index, decode_index = _codec(target)

    def encode(w, tag):
        if not source.accepts(w):
            raise ValueError('invalid source witness')
        return encode_index(rank(w)*d+tag)

    def decode(w):
        if not target.accepts(w):
            raise ValueError('invalid clique witness')
        i, tag = divmod(decode_index(w),d)
        return unrank(i),tag

    label = f'{target.graph.nvertices}.{len(target.graph.edges)}.{target.threshold}.{d}'
    return Reduction(f'{source_id}:ranked-fifteen:clique:frontier:{label}',source_id,'clique',source,target,
                     'bijective' if d==1 else 'constant_factor',target.size,
                     lambda w: decode(w)[0],lambda w: encode(w,0),
                     {'count_factor':d} if d>1 else None,
                     encode if d>1 else None,decode if d>1 else None)
