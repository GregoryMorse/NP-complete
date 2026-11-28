"""Certified binary-ILP interval reasons inside Boolean search.

Recognized modules require a complete trusted encoding under a signed injective
renaming. Discovery and cut selection may be heuristic; reason validity is not.
This transfers a native row bound, not yet general cutting-plane analysis.
"""
from dataclasses import dataclass
from .classic import BinaryILP,ilp_to_cnf
from .solvers import _normalize


@dataclass(frozen=True)
class RowReason:
    row:int
    assumptions:tuple[int,...]
    clause:tuple[int,...]


class LinearModule:
    def __init__(self,reduction,host,*,literal_map=None):
        if reduction.id!='ilp_to_cnf' or not isinstance(reduction.source,BinaryILP):raise ValueError('verified ILP encoding required')
        options=reduction.metadata['classic_entry']['options']
        expected=ilp_to_cnf(reduction.source,**options)
        if expected.target!=reduction.target:raise ValueError('altered module encoding')
        # A constant contradiction has no original-variable interface to bind.
        if expected.target.nvars<reduction.source.nvars:raise ValueError('constant false encoding needs no native module')
        n=expected.target.nvars
        mapping={i:i for i in range(1,n+1)} if literal_map is None else dict(literal_map)
        if (set(mapping)!=set(range(1,n+1)) or any(type(x) is not int or not 0<abs(x)<=host.nvars for x in mapping.values())
            or len({abs(x) for x in mapping.values()})!=n):raise ValueError('full injective signed map required')
        clauses=tuple(tuple(mapping[abs(x)]*(1 if x>0 else -1) for x in c) for c in expected.target.clauses)
        if not set(_normalize(clauses))<=set(_normalize(host.clauses)):raise ValueError('host lacks complete module')
        self.problem=host;self.source=reduction.source;self.mapping=mapping

    def verify_reason(self,reason):
        if not isinstance(reason,RowReason) or type(reason.row) is not int or not 0<=reason.row<len(self.source.rhs):return False
        literals=reason.assumptions
        if any(type(x) is not int or not 0<abs(x)<=self.source.nvars for x in literals) or len({abs(x) for x in literals})!=len(literals):return False
        assigned={abs(x)-1:x>0 for x in literals};row=self.source.matrix[reason.row]
        lower=sum(a*assigned[i] if i in assigned else min(0,a) for i,a in enumerate(row))
        clause=tuple(sorted(-self.mapping[abs(x)]*(1 if x>0 else -1) for x in literals))
        return lower>self.source.rhs[reason.row] and reason.clause==clause

    def reasons(self,assigned):
        known={i:assigned[abs(self.mapping[i+1])]==(self.mapping[i+1]>0) for i in range(self.source.nvars) if abs(self.mapping[i+1]) in assigned}
        for j,(row,rhs) in enumerate(zip(self.source.matrix,self.source.rhs)):
            assumptions=tuple((i+1)*(1 if known[i] else -1) for i,a in enumerate(row) if a and i in known)
            lower=sum(a*known[i] if i in known else min(0,a) for i,a in enumerate(row))
            candidates=[assumptions] if lower>rhs else [assumptions+((i+1)*(1 if a>0 else -1),) for i,a in enumerate(row) if a and i not in known and lower+abs(a)>rhs]
            for values in candidates:
                clause=tuple(sorted(-self.mapping[abs(x)]*(1 if x>0 else -1) for x in values))
                reason=RowReason(j,values,clause)
                if not self.verify_reason(reason):raise AssertionError('row certificate failed')
                yield reason
