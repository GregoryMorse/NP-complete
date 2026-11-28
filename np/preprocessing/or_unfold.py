"""Semantic OR-gadget reversal, independent of the forward construction.

Complete for a supplied bounded private-variable interface, not an unbounded
catalogue search. Every occurrence of an eliminated variable is included.
"""
from dataclasses import dataclass
from itertools import combinations

from np.model import CNF,CNFSize
from np.reductions import Reduction


def _bits(code,width):return tuple(bool(code & (1<<i)) for i in range(width))
def _code(values):return sum(int(v)<<i for i,v in enumerate(values))


@dataclass(frozen=True)
class UnfoldLimits:
    max_private: int=4
    max_boundary: int=8
    max_bits: int=12
    max_clauses: int=64
    max_candidates: int=1000
    max_projection_clauses: int=256
    max_output_width: int=16

    def __post_init__(self):
        for value in (self.max_private,self.max_boundary,self.max_bits,self.max_clauses,self.max_candidates,self.max_projection_clauses,self.max_output_width):
            if type(value) is not int or value<0:raise ValueError('nonnegative integer budgets required')
        if self.max_bits>16 or self.max_private>self.max_bits or self.max_boundary>self.max_bits:
            raise ValueError('bounded semantic audit supports at most sixteen interface bits')


@dataclass(frozen=True)
class GadgetCompression:
    original: CNF
    compressed: CNF
    private: tuple
    boundary: tuple
    public: tuple
    block_indices: tuple
    fibers: tuple
    projected_clauses: tuple
    semantic_kind: str
    predicted_size: CNFSize

    @property
    def predicted_parameters(self):
        omitted=set(self.block_indices)
        width=max(max((len(row) for i,row in enumerate(self.original.clauses) if i not in omitted),default=0),
                  max(map(len,self.projected_clauses),default=0))
        size=self.predicted_size
        return dict(n=size.variables,m=size.clauses,L=size.literals,k=width,k_bound=None,
                    variable_id_bits=max(1,size.variables.bit_length()),witness_bits=size.variables)

    @property
    def wide_clause(self):
        if self.semantic_kind!='or':raise ValueError('projection is not one OR clause')
        return self.projected_clauses[0] if self.projected_clauses else None

    @property
    def extension_factor(self):
        sizes={len(f) for f in self.fibers if f}
        return next(iter(sizes)) if len(sizes)==1 else 1 if not sizes else None

    @property
    def counting(self):
        q=self.extension_factor
        return 'bijective' if q==1 else 'uniform_extension' if q is not None else 'weighted_extension'

    def project(self,values):
        values=tuple(values)
        if not self.original.accepts(values):raise ValueError('invalid original model')
        result=tuple(values[i-1] for i in self.public)
        if not self.compressed.accepts(result):raise AssertionError('invalid projection')
        return result

    def _fiber(self,values):
        values=tuple(values)
        if not self.compressed.accepts(values):raise ValueError('invalid compressed model')
        positions={v:i for i,v in enumerate(self.public)}
        boundary=_code(tuple(values[positions[v]] for v in self.boundary))
        return self.fibers[boundary]

    def extend(self,values,tag=0):
        values=tuple(values);fiber=self._fiber(values)
        if type(tag) is not int or not 0<=tag<len(fiber):raise ValueError('extension tag out of range')
        original=[False]*self.original.nvars
        for variable,value in zip(self.public,values):original[variable-1]=value
        for variable,value in zip(self.private,_bits(fiber[tag],len(self.private))):original[variable-1]=value
        result=tuple(original)
        if not self.original.accepts(result):raise AssertionError('invalid reconstructed model')
        return result

    def decompose(self,values):
        values=tuple(values);compressed=self.project(values)
        private=_code(tuple(values[v-1] for v in self.private))
        return compressed,self._fiber(compressed).index(private)

    def weight(self,values):return len(self._fiber(values))

    def recover_original_count(self,compressed_count):
        if type(compressed_count) is not int or compressed_count<0:raise ValueError('nonnegative count required')
        if self.extension_factor is None:raise ValueError('nonuniform fibers require weighted counting')
        # This is reversal: original_count=q*compressed_count, not division.
        return compressed_count*self.extension_factor

    def as_reduction(self):
        if self.counting!='bijective':raise ValueError('raw compression is not a witness bijection')
        return Reduction('EXP-GADGET-UNFOLD','3sat' if self.original.is_3cnf else 'sat',
            '3sat' if self.compressed.is_3cnf else 'sat',self.original,self.compressed,'bijective',
            self.predicted_size,self.extend,self.project,
            dict(experimental=True,registered=False,private=self.private,boundary=self.boundary,
                 full_occurrence_guard=True,semantic_kind=self.semantic_kind,source_parameters=self.original.parameters,
                 target_parameters=self.compressed.parameters,predicted_parameters=self.predicted_parameters,
                 formulas=dict(n='n-h',m='m-r+s',L='L-L_block+L_clause')))


def _inspect(problem,private,*,protected=(),limits=UnfoldLimits(),or_only=False):
    private=tuple(private);protected=tuple(protected)
    if not private or len(set(private))!=len(private):raise ValueError('distinct nonempty private variables required')
    if any(type(v) is not int or not 1<=v<=problem.nvars for v in private+protected):
        raise ValueError('variables must lie in the declared universe')
    private=tuple(sorted(private));hidden=set(private)
    if hidden.intersection(protected):raise ValueError('protected variable cannot be eliminated')
    block_indices=tuple(i for i,row in enumerate(problem.clauses) if any(abs(lit) in hidden for lit in row))
    block=tuple(problem.clauses[i] for i in block_indices)
    boundary=tuple(sorted({abs(lit) for row in block for lit in row}-hidden))
    if (len(private)>limits.max_private or len(boundary)>limits.max_boundary or
        len(private)+len(boundary)>limits.max_bits or len(block)>limits.max_clauses):
        return None
    variables=boundary+private;positions={v:i for i,v in enumerate(variables)}
    fibers=[]
    for b in range(1<<len(boundary)):
        boundary_values=_bits(b,len(boundary));accepted=[]
        for y in range(1<<len(private)):
            values=boundary_values+_bits(y,len(private))
            if all(any(values[positions[abs(lit)]]==(lit>0) for lit in row) for row in block):accepted.append(y)
        fibers.append(tuple(accepted))
    bad=tuple(b for b,ys in enumerate(fibers) if not ys)
    if not bad:
        projected_clauses=();semantic_kind='or'
    else:
        literals=[]
        for j,v in enumerate(boundary):
            first=bool(bad[0] & (1<<j))
            if all(bool(b & (1<<j))==first for b in bad):literals.append(-v if first else v)
        wide_clause=tuple(literals)
        one_or=all(bool(ys)==any(bool(b & (1<<boundary.index(abs(lit))))==(lit>0)
                                for lit in wide_clause) for b,ys in enumerate(fibers))
        if one_or:projected_clauses=(wide_clause,);semantic_kind='or'
        else:
            if or_only or len(bad)>limits.max_projection_clauses:return None
            projected_clauses=tuple(tuple(-v if b & (1<<j) else v for j,v in enumerate(boundary)) for b in bad)
            semantic_kind='truth-table'
            for parity in (0,1):
                if all(bool(ys)==(b.bit_count()%2==parity) for b,ys in enumerate(fibers)):
                    semantic_kind='xor';break
    if len(projected_clauses)>limits.max_projection_clauses or any(len(row)>limits.max_output_width for row in projected_clauses):return None
    public=tuple(v for v in range(1,problem.nvars+1) if v not in hidden)
    rename={v:i+1 for i,v in enumerate(public)}
    selected=set(block_indices)
    rows=[row for i,row in enumerate(problem.clauses) if i not in selected]
    rows.extend(projected_clauses)
    mapped=tuple(tuple(rename[abs(lit)] if lit>0 else -rename[abs(lit)] for lit in row) for row in rows)
    compressed=CNF(len(public),mapped)
    predicted=CNFSize(problem.nvars-len(private),len(problem.clauses)-len(block)+len(projected_clauses),
        problem.size.literals-sum(map(len,block))+sum(map(len,projected_clauses)))
    return GadgetCompression(problem,compressed,private,boundary,public,block_indices,tuple(fibers),projected_clauses,semantic_kind,predicted)


def inspect_gadget(problem,private,*,protected=(),limits=UnfoldLimits()):
    """Exact existential projection of any Boolean block within the budgets.

    Non-OR relations use a bounded canonical CNF, which need not be minimal.
    Every raw extension remains represented by its explicit reconstruction tag.
    """
    return _inspect(problem,private,protected=protected,limits=limits)


def inspect_or_gadget(problem,private,*,protected=(),limits=UnfoldLimits()):
    return _inspect(problem,private,protected=protected,limits=limits,or_only=True)


@dataclass(frozen=True)
class GadgetSearch:
    candidates: tuple
    attempted: int
    complete: bool
    scope: str='all private subsets up to the requested size within interface, row and projected-row budgets'


def find_gadgets(problem,*,max_private=1,protected=(),limits=UnfoldLimits(),relation="any"):
    if relation not in ("any","or"):raise ValueError("unknown semantic relation filter")
    protected=tuple(protected)
    if type(max_private) is not int or not 0<=max_private<=limits.max_private:raise ValueError('private search depth exceeds budget')
    if any(type(v) is not int or not 1<=v<=problem.nvars for v in protected):raise ValueError('invalid protected variable')
    eligible=[v for v in range(1,problem.nvars+1) if v not in protected]
    found=[];attempted=0
    for h in range(1,min(max_private,len(eligible))+1):
        for subset in combinations(eligible,h):
            if attempted>=limits.max_candidates:return GadgetSearch(tuple(found),attempted,False)
            attempted+=1
            inspector=inspect_or_gadget if relation=="or" else inspect_gadget
            item=inspector(problem,subset,protected=protected,limits=limits)
            if item is not None:found.append(item)
    return GadgetSearch(tuple(found),attempted,True)


def find_or_gadgets(problem,*,max_private=1,protected=(),limits=UnfoldLimits()):
    return find_gadgets(problem,max_private=max_private,protected=protected,limits=limits,relation="or")


@dataclass(frozen=True)
class ORUnfolding:
    original: CNF
    reduced: CNF
    steps: tuple
    budget_exhausted: bool

    @property
    def public_variables(self):
        labels=tuple(range(1,self.original.nvars+1))
        for step in self.steps:labels=tuple(labels[i-1] for i in step.public)
        return labels

    def translate_assumptions(self,literals):
        mapping={v:i+1 for i,v in enumerate(self.public_variables)};output=[]
        for lit in literals:
            if type(lit) is not int or lit==0 or abs(lit)>self.original.nvars:raise ValueError('invalid original assumption')
            if abs(lit) not in mapping:raise ValueError('assumption variable was eliminated; protect it before preprocessing')
            output.append(mapping[abs(lit)] if lit>0 else -mapping[-lit])
        return tuple(output)

    def extend(self,values):
        values=tuple(values)
        if not self.reduced.accepts(values):raise ValueError('invalid reduced model')
        for step in reversed(self.steps):values=step.extend(values)
        return values

    def project(self,values):
        values=tuple(values)
        if not self.original.accepts(values):raise ValueError('invalid original model')
        for step in self.steps:values=step.project(values)
        return values


def unfold_exact_or_gadgets(problem,*,protected=(),max_rounds=16,max_private=1,limits=UnfoldLimits()):
    if type(max_rounds) is not int or max_rounds<0:raise ValueError('nonnegative round budget required')
    protected=tuple(protected)
    if any(type(v) is not int or not 1<=v<=problem.nvars for v in protected):raise ValueError('invalid protected variable')
    current=problem;protected=set(protected);steps=[];exhausted=False
    for _ in range(max_rounds):
        search=find_or_gadgets(current,max_private=max_private,protected=protected,limits=limits)
        exhausted|=not search.complete
        exact=[c for c in search.candidates if c.counting=='bijective']
        if not exact:return ORUnfolding(problem,current,tuple(steps),exhausted)
        selected=min(exact,key=lambda c:(c.compressed.nvars,c.compressed.size.clauses,c.compressed.size.literals,c.private))
        protected={i+1 for i,v in enumerate(selected.public) if v in protected}
        steps.append(selected);current=selected.compressed
    return ORUnfolding(problem,current,tuple(steps),True)
