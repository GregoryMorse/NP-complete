"""Ranks 6--10: full witnesses, deterministic native search, direct bijections.

All integer arithmetic is exact. Indexed equal/empty exact-cover rows and free
Boolean variables remain distinguishable. No optimum-only witness convention.
"""
from dataclasses import dataclass
from collections import Counter
from functools import lru_cache
from itertools import product, combinations

from .graphs import Graph
from .model import CNF
from .circuits import CircuitCNF
from .reductions import Reduction


def signed_bits(values):
    return max((1+(x if x>=0 else ~x).bit_length() for x in values),default=1)


def _bits(w,n):
    return isinstance(w,tuple) and len(w)==n and all(type(x) is bool for x in w)


@dataclass(frozen=True)
class ILPSize:
    variables:int
    rows:int
    nonzeros:int
    coefficient_bits:int
    rhs_bits:int


@dataclass(frozen=True)
class BinaryILP:
    nvars:int
    matrix:tuple
    rhs:tuple
    coefficient_bits:int=2
    rhs_bits:int=2

    def __post_init__(self):
        if type(self.nvars) is not int or self.nvars<0:raise ValueError("nonnegative variable count required")
        object.__setattr__(self,"matrix",tuple(tuple(r) for r in self.matrix))
        object.__setattr__(self,"rhs",tuple(self.rhs))
        if len(self.matrix)!=len(self.rhs) or any(len(r)!=self.nvars for r in self.matrix):raise ValueError("matrix dimensions")
        for width,values in ((self.coefficient_bits,[x for r in self.matrix for x in r]),(self.rhs_bits,self.rhs)):
            if type(width) is not int or width<1:raise ValueError("positive signed bit width required")
            if any(type(x) is not int or not -(1<<(width-1))<=x<(1<<(width-1)) for x in values):raise ValueError("signed integer outside declared width")

    @property
    def parameters(self):
        n,m=self.nvars,len(self.rhs)
        return dict(n=n,m=m,nnz=sum(x!=0 for r in self.matrix for x in r),b_A=self.coefficient_bits,
                    b_rhs=self.rhs_bits,integer_payload_bits=n*m*self.coefficient_bits+m*self.rhs_bits,
                    signed=True,representation="dense",witness_bits=n)

    @property
    def size(self):
        p=self.parameters
        return ILPSize(p['n'],p['m'],p['nnz'],p['b_A'],p['b_rhs'])

    def accepts(self,w):
        return _bits(w,self.nvars) and all(sum(a*b for a,b in zip(r,w))<=s for r,s in zip(self.matrix,self.rhs))


@dataclass(frozen=True)
class SubsetSize:
    vertices:int
    edges:int
    threshold:int
    threshold_bits:int


KINDS=('vertex-cover','independent-set','clique')


@dataclass(frozen=True)
class VertexSubset:
    graph:Graph
    threshold:int
    kind:str

    def __post_init__(self):
        if self.graph.directed or self.kind not in KINDS or type(self.threshold) is not int:raise ValueError("simple undirected subset problem required")

    @property
    def parameters(self):
        n=self.graph.nvertices
        return dict(n_v=n,m_e=len(self.graph.edges),k=self.threshold,b_k=signed_bits((self.threshold,)),
                    kind=self.kind,threshold_semantics="at_most" if self.kind=='vertex-cover' else "at_least",
                    vertex_id_bits=max(1,(n-1).bit_length()),witness_bits=n)

    @property
    def size(self):
        return SubsetSize(self.graph.nvertices,len(self.graph.edges),self.threshold,signed_bits((self.threshold,)))

    def accepts(self,w):
        n=self.graph.nvertices
        if not _bits(w,n):return False
        if self.kind=='vertex-cover':return sum(w)<=self.threshold and all(w[a] or w[b] for a,b in self.graph.edges)
        if sum(w)<self.threshold:return False
        if self.kind=='independent-set':return not any(w[a] and w[b] for a,b in self.graph.edges)
        edges=set(self.graph.edges)
        return all((a,b) in edges for a,b in combinations((i for i,x in enumerate(w) if x),2))


@dataclass(frozen=True)
class CoverSize:
    universe:int
    sets:int
    incidences:int


@dataclass(frozen=True)
class ExactCover:
    universe:int
    sets:tuple

    def __post_init__(self):
        if type(self.universe) is not int or self.universe<0:raise ValueError("nonnegative universe required")
        raw=tuple(tuple(r) for r in self.sets)
        if any(type(x) is not int or not 0<=x<self.universe for r in raw for x in r):raise ValueError("element outside universe")
        rows=tuple(tuple(sorted(set(r))) for r in raw)
        object.__setattr__(self,'sets',rows)

    @property
    def parameters(self):
        u,t=self.universe,len(self.sets)
        frequencies=Counter(i for row in self.sets for i in row)
        return dict(u=u,t=t,I=sum(map(len,self.sets)),s_max=max(map(len,self.sets),default=0),
                    n_empty=self.sets.count(()),f_max=max(frequencies.values(),default=0),
                    element_id_bits=max(1,(u-1).bit_length()),set_id_bits=max(1,(t-1).bit_length()),
                    indexed_sets=True,witness_bits=t)

    @property
    def size(self):return CoverSize(self.universe,len(self.sets),sum(map(len,self.sets)))

    def accepts(self,w):
        if not _bits(w,len(self.sets)):
            return False
        seen=set()
        for selected,row in zip(w,self.sets):
            if selected:
                if seen.intersection(row):
                    return False
                seen.update(row)
        return len(seen)==self.universe


def brute_witnesses(problem):
    """Independent exhaustive oracle; never used by a native solver."""
    for w in product((False,True),repeat=problem.parameters['witness_bits']):
        if problem.accepts(w):yield w


def ilp_models(p):
    """Row interval propagation, fail-first branching; retains free completions."""
    n=p.nvars
    values=[None]*n
    def visit():
        forced=[]
        while True:
            force=None
            for row,rhs in zip(p.matrix,p.rhs):
                lower=sum(a*(values[i] if values[i] is not None else int(a<0)) for i,a in enumerate(row))
                if lower>rhs:
                    for i in forced:values[i]=None
                    return
                for i,a in enumerate(row):
                    if values[i] is None and lower+abs(a)>rhs:
                        force=(i,a<0);break
                if force is not None:break
            if force is None:break
            i,b=force;values[i]=b;forced.append(i)
        unset=[i for i,b in enumerate(values) if b is None]
        if not unset:yield tuple(values)
        else:
            i=max(unset,key=lambda i:sum(abs(r[i]) for r in p.matrix))
            for b in (False,True):
                values[i]=b;yield from visit()
            values[i]=None
        for i in forced:values[i]=None
    yield from visit()


def _conflicts(p):
    n=p.graph.nvertices
    adj=[0]*n
    for a,b in p.graph.edges:adj[a]|=1<<b;adj[b]|=1<<a
    if p.kind=='clique':adj=[((1<<n)-1) ^ (1<<i) ^ a for i,a in enumerate(adj)]
    return adj


def subset_models(p):
    """Graph subsets share the native conflict-bitset kernel with set packing."""
    from .families.independent_sets import models
    need=p.graph.nvertices-p.threshold if p.kind=='vertex-cover' else p.threshold
    for w in models(_conflicts(p),need):
        yield tuple(not b for b in w) if p.kind=='vertex-cover' else w


def exact_cover_models(p):
    """Shared Algorithm X; row identity and free empty-row choices survive."""
    from .families.exact_cover import models
    return models(p)


def native_models(p):
    if isinstance(p,BinaryILP):return ilp_models(p)
    if isinstance(p,VertexSubset):return subset_models(p)
    if isinstance(p,ExactCover):return exact_cover_models(p)
    raise TypeError("unsupported classic relation")


def solve(p):return next(native_models(p),None)
def count(p):
    """Memoized residual counts, including independent free choices."""
    if isinstance(p,VertexSubset):
        from .families.independent_sets import count as independent_count
        need=p.graph.nvertices-p.threshold if p.kind=='vertex-cover' else p.threshold
        return independent_count(_conflicts(p),need)
    if isinstance(p,ExactCover):
        from .families.exact_cover import count as cover_count
        return cover_count(p)
    if isinstance(p,BinaryILP):
        order=tuple(sorted(range(p.nvars),key=lambda i:-sum(abs(r[i]) for r in p.matrix)))
        suffix_min=[tuple(sum(min(0,r[i]) for i in order[k:]) for r in p.matrix) for k in range(p.nvars+1)]
        suffix_max=[tuple(sum(max(0,r[i]) for i in order[k:]) for r in p.matrix) for k in range(p.nvars+1)]
        @lru_cache(None)
        def visit(k,budgets):
            if any(lo>b for lo,b in zip(suffix_min[k],budgets)):return 0
            if all(hi<=b for hi,b in zip(suffix_max[k],budgets)):return 1<<(p.nvars-k)
            if k==p.nvars:return 1
            i=order[k]
            return visit(k+1,budgets)+visit(k+1,tuple(b-r[i] for b,r in zip(budgets,p.matrix)))
        return visit(0,p.rhs)
    raise TypeError('unsupported classic relation')


def _ilp(n,rows,rhs):
    rows=tuple(tuple(r) for r in rows);rhs=tuple(rhs)
    return BinaryILP(n,rows,rhs,signed_bits(x for r in rows for x in r),signed_bits(rhs))


def normalized_clauses(p):
    if not p.is_3cnf:raise ValueError("width at most three required")
    return tuple(sorted({tuple(sorted(set(c),key=lambda x:(abs(x),x))) for c in p.clauses
                         if not any(-x in c for x in c)}))


def local_choices(p):
    clauses=normalized_clauses(p)
    choices=[]
    for c in clauses:
        variables=tuple(abs(x)-1 for x in c)
        allowed=[bits for bits in product((False,True),repeat=len(c)) if any(b==(x>0) for b,x in zip(bits,c))]
        choices.append((variables,allowed))
    return clauses,choices


def _reduction(fn,source,target,_source_id,_target_id,encode,decode,**options):
    from .lab import relation_ids
    if _source_id not in relation_ids(source) or _target_id not in relation_ids(target):
        raise ValueError('constructor witness relation does not match its source or target ID')
    from .formulas import predict_parameters as predict
    entry=dict(id=fn,source=_source_id,target=_target_id,function=fn,options=options,counting='bijective')
    def forward(w):
        if not source.accepts(w):raise ValueError("invalid source witness")
        result=tuple(encode(w))
        if not target.accepts(result):raise AssertionError("invalid encoded witness")
        return result
    def backward(w):
        if not target.accepts(w):raise ValueError("invalid target witness")
        result=tuple(decode(w))
        if not source.accepts(result):raise AssertionError("invalid decoded witness")
        if forward(result)!=w:raise AssertionError("target auxiliary assignment is not unique")
        return result
    # Compare independent arithmetic before any witness is visited.
    if predict(entry,source)!=target.parameters:raise AssertionError((fn,predict(entry,source),target.parameters))
    return Reduction(fn,_source_id,_target_id,source,target,'bijective',target.size,backward,forward,{'classic_entry':entry})


def cnf_to_ilp(p,*,source_id='sat'):
    if source_id=='3sat' and not p.is_3cnf:raise ValueError("3sat input")
    rows=[];rhs=[]
    for c in p.clauses:
        r=[0]*p.nvars
        for x in c:r[abs(x)-1]+=1 if x<0 else -1
        rows.append(r);rhs.append(sum(x<0 for x in c)-1)
    target=_ilp(p.nvars,rows,rhs)
    return _reduction('cnf_to_ilp',p,target,source_id,'binary-ilp',tuple,tuple,source_id=source_id)


def ilp_to_cnf(p, *, width_three=False, encoding='clausal', target_id=None):
    from .transforms.ilp_cnf import build
    return build(p, width_three=width_three, encoding=encoding, target_id=target_id)


def subset_duality(p,*,target_id):
    if target_id not in KINDS or target_id==p.kind:raise ValueError("different subset relation required")
    complement=(p.kind=='clique') != (target_id=='clique')
    negate=(p.kind=='vertex-cover') != (target_id=='vertex-cover')
    graph=p.graph
    if complement:
        edges=set(graph.edges);graph=Graph(graph.nvertices,tuple(e for e in combinations(range(graph.nvertices),2) if e not in edges),False)
    target=VertexSubset(graph,graph.nvertices-p.threshold if negate else p.threshold,target_id)
    convert=lambda w:tuple(not b for b in w) if negate else tuple(w)
    return _reduction('subset_duality',p,target,p.kind,target_id,convert,convert,target_id=target_id)


def conflict_pairs(p):
    if p.kind!='clique':return p.graph.edges
    edges=set(p.graph.edges)
    return tuple(e for e in combinations(range(p.graph.nvertices),2) if e not in edges)


def subset_to_ilp(p, *, compact=True, encoding='payload', mask_strategy='checked-greedy'):
    from .transforms.subset_ilp import build
    return build(p, compact=compact, encoding=encoding, mask_strategy=mask_strategy)


def subset_to_cnf(p,*,width_three=False):
    n=p.graph.nvertices;cover=p.kind=='vertex-cover'
    bound=p.threshold if cover else n-p.threshold
    target_id = '3sat' if width_three else 'sat'
    if bound <= 0:
        edge_count = len(p.graph.edges)
        conflicts = n * (n - 1) // 2 - edge_count if p.kind == 'clique' else edge_count
        target = CNF(0, () if bound == 0 and conflicts == 0 else ((),))
        return _reduction('subset_to_cnf', p, target, p.kind, target_id,
                          lambda w: (), lambda w: (not cover,) * n, width_three=width_three)
    active=bound<n
    circuit=CircuitCNF(n,constant=active)
    for a,b in conflict_pairs(p):circuit.clause((a+1,b+1) if cover else (-a-1,-b-1))
    if active:
        width=n.bit_length();word=(circuit.false,)*width
        for i in range(n):word=circuit.add_words(word,(i+1 if cover else -i-1,)+(circuit.false,)*(width-1))
        circuit.at_most_constant(word,bound)
    return _reduction('subset_to_cnf',p,circuit.finish(),p.kind,target_id,circuit.evaluate,
                      lambda w:w[:n],width_three=width_three)


def threecnf_to_independent_set(p):
    from .encodings.local_tuples import build
    layout=build(p)
    target=VertexSubset(layout.graph,layout.independent_bound,'independent-set')
    return _reduction('threecnf_to_independent_set',p,target,'3sat','independent-set',layout.encode,layout.decode)


def threecnf_to_exact_cover(p):
    clauses,choices=local_choices(p)
    if () in clauses:
        return _reduction('threecnf_to_exact_cover',p,ExactCover(1,()),'3sat','exact-cover',lambda w:(),lambda w:())
    u=p.nvars+len(clauses);variable_rows=[[i] for i in range(p.nvars) for _ in range(2)];local_rows=[];blocks=[]
    for j,(variables,allowed) in enumerate(choices):
        ports={}
        for i in variables:
            ports[i]=(u,u+1);u+=2
            for b in (False,True):variable_rows[2*i+int(b)].append(ports[i][int(b)])
        block=[]
        for bits in allowed:
            block.append(2*p.nvars+len(local_rows))
            local_rows.append([p.nvars+j]+[ports[i][int(not b)] for i,b in zip(variables,bits)])
        blocks.append(tuple(block))
    target=ExactCover(u,tuple(variable_rows+local_rows))
    def encode(w):
        selected={2*i+int(b) for i,b in enumerate(w)}
        for block,(variables,allowed) in zip(blocks,choices):selected.add(block[allowed.index(tuple(w[i] for i in variables))])
        return tuple(i in selected for i in range(len(target.sets)))
    return _reduction('threecnf_to_exact_cover',p,target,'3sat','exact-cover',encode,
                      lambda w:tuple(w[2*i+1] for i in range(p.nvars)))


def exact_cover_to_cnf(p,*,width_three=False,encoding='auto'):
    from .encodings.set_cnf import plan
    circuit=plan(p,width_three=width_three,encoding=encoding)
    return _reduction('exact_cover_to_cnf',p,circuit.finish(),'exact-cover','3sat' if width_three else 'sat',
                      circuit.evaluate,lambda w:w[:len(p.sets)],width_three=width_three,encoding=encoding)


def exact_cover_to_ilp(p):
    from .encodings.cover_ilp import compile_cover

    return _reduction('exact_cover_to_ilp',p,compile_cover(p),'exact-cover','binary-ilp',tuple,tuple)
