"""Indexed set cover / hitting set with full bounded-subset witnesses."""
from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations,product
from math import comb

from .classic import ExactCover,VertexSubset,_bits,_ilp,signed_bits,_reduction


@dataclass(frozen=True)
class SetSize:
    universe:int
    sets:int
    incidences:int
    threshold:int
    threshold_bits:int


@dataclass(frozen=True)
class BoundedSetSystem:
    universe:int
    sets:tuple
    threshold:int
    kind:str='set-cover'

    def __post_init__(self):
        if self.kind not in ('set-cover','hitting-set') or type(self.threshold) is not int:raise ValueError('set domain / signed threshold required')
        normalized=ExactCover(self.universe,self.sets)
        object.__setattr__(self,'sets',normalized.sets)

    @property
    def parameters(self):
        p=ExactCover(self.universe,self.sets).parameters
        p.update(k=self.threshold,b_k=signed_bits((self.threshold,)),kind=self.kind,
                 witness_bits=len(self.sets) if self.kind=='set-cover' else self.universe)
        return p

    @property
    def size(self):return SetSize(self.universe,len(self.sets),sum(map(len,self.sets)),self.threshold,signed_bits((self.threshold,)))

    def accepts(self,w):
        if not _bits(w,self.parameters['witness_bits']) or sum(w)>self.threshold:return False
        if self.kind=='set-cover':return all(any(w[j] and i in r for j,r in enumerate(self.sets)) for i in range(self.universe))
        return all(any(w[i] for i in r) for r in self.sets)


def obligations(p):
    if p.kind=='set-cover':return tuple(sum(1<<j for j,r in enumerate(p.sets) if i in r) for i in range(p.universe))
    return tuple(sum(1<<i for i in r) for r in p.sets)


def models(p):
    n=p.parameters['witness_bits'];rows=obligations(p)
    def visit(available,uncovered,budget,selected):
        if budget<0:return
        if not uncovered:
            free=[i for i in range(n) if available & (1<<i)]
            for size in range(min(budget,len(free))+1):
                for extra in combinations(free,size):
                    chosen=selected|sum(1<<i for i in extra)
                    yield tuple(bool(chosen & (1<<i)) for i in range(n))
            return
        pivot=min(uncovered,key=lambda j:(rows[j]&available).bit_count())
        options=rows[pivot]&available
        if not options or budget==0:return
        i=max((i for i in range(n) if options & (1<<i)),key=lambda i:sum(bool(rows[j] & (1<<i)) for j in uncovered))
        bit=1<<i;remaining=available ^ bit
        yield from visit(remaining,tuple(j for j in uncovered if not rows[j]&bit),budget-1,selected|bit)
        yield from visit(remaining,uncovered,budget,selected)
    yield from visit((1<<n)-1,tuple(range(len(rows))),p.threshold,0)


def count(p):
    n=p.parameters['witness_bits'];rows=obligations(p)
    @lru_cache(None)
    def visit(available,uncovered,budget):
        if budget<0:return 0
        if not uncovered:return sum(comb(available.bit_count(),j) for j in range(min(budget,available.bit_count())+1))
        pivot=min(uncovered,key=lambda j:(rows[j]&available).bit_count());options=rows[pivot]&available
        if not options or budget==0:return 0
        bit=options & -options;remaining=available ^ bit
        return visit(remaining,tuple(j for j in uncovered if not rows[j]&bit),budget-1)+visit(remaining,uncovered,budget)
    return visit((1<<n)-1,tuple(range(len(rows))),p.threshold)


def solve(p):return next(models(p),None)


def set_duality(p):
    rows=tuple(tuple(j for j,r in enumerate(p.sets) if i in r) for i in range(p.universe))
    kind='hitting-set' if p.kind=='set-cover' else 'set-cover'
    target=BoundedSetSystem(len(p.sets),rows,p.threshold,kind)
    return _reduction('set_duality',p,target,p.kind,kind,tuple,tuple)


def set_to_ilp(p):
    n=p.parameters['witness_bits'];rows=obligations(p)
    matrix=[tuple(-int(bool(mask & (1<<i))) for i in range(n)) for mask in rows]
    matrix.append((1,)*n)
    target=_ilp(n,matrix,(-1,)*len(rows)+(p.threshold,))
    return _reduction('set_to_ilp',p,target,p.kind,'binary-ilp',tuple,tuple)


def vertex_cover_to_set(p,*,target_id):
    if not isinstance(p,VertexSubset) or p.kind!='vertex-cover' or target_id not in ('set-cover','hitting-set'):raise ValueError('vertex cover to set-cover/hitting-set required')
    graph=p.graph
    if target_id=='set-cover':
        target=BoundedSetSystem(len(graph.edges),tuple(tuple(j for j,e in enumerate(graph.edges) if i in e) for i in range(graph.nvertices)),p.threshold,target_id)
    else:target=BoundedSetSystem(graph.nvertices,graph.edges,p.threshold,target_id)
    return _reduction('vertex_cover_to_set',p,target,'vertex-cover',target_id,tuple,tuple,target_id=target_id)
