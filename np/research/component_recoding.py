"""Guarded isolated OR-family recoding; experimental, outside the registry.

All selected variables occur once. Known codec portfolios are selected by an
explicit objective; this does not claim unrestricted optimality at every arity.
"""
from collections import Counter
from np.model import CNF,CNFSize
from np.reductions import Reduction,cnf_to_3cnf
from np.research.or_family import or_codecs


def isolated_clause_indices(problem: CNF,widths=None):
    if widths is not None:
        widths=tuple(widths)
        if any(type(w) is not int or w<4 for w in widths):raise ValueError('isolated codec widths must be at least four')
    uses=Counter(abs(lit) for row in problem.clauses for lit in row)
    return tuple(i for i,row in enumerate(problem.clauses) if (len(row)>=4 if widths is None else len(row) in widths)
        and len({abs(lit) for lit in row})==len(row) and all(uses[abs(lit)]==1 for lit in row))


def isolated_or4_indices(problem: CNF):return isolated_clause_indices(problem,(4,))


def _compile(problem,widths,objective):
    if objective not in ('clauses','literals','width'):raise ValueError('unknown codec objective')
    def key(c):
        n,m,L,k=c.cost
        return (n,m,L,k) if objective=='clauses' else (n,L,m,k) if objective=='literals' else (k,n,m,L)
    selected=isolated_clause_indices(problem,widths);chosen=set(selected);blocks=[];rows=[];extra_count=0
    for i,row in enumerate(problem.clauses):
        if i not in chosen:rows.append(row);continue
        codec=min(or_codecs(len(row)),key=key)
        extra=codec.target.nvars-len(row)
        if extra<0:raise AssertionError('long-clause codec must retain at least its source width')
        slots=tuple(abs(lit) for lit in row)+tuple(range(problem.nvars+extra_count+1,problem.nvars+extra_count+extra+1))
        extra_count+=extra;blocks.append((row,slots,codec))
        rows.extend(tuple(slots[abs(lit)-1] if lit>0 else -slots[abs(lit)-1] for lit in clause)
                    for clause in codec.target.clauses)
    intermediate=CNF(problem.nvars+extra_count,tuple(rows));prefix=cnf_to_3cnf(intermediate)
    s=sum(max(len(row)-3,0) for i,row in enumerate(problem.clauses) if i not in chosen)
    delta_m=sum(c.target.size.clauses-1 for _,_,c in blocks)
    delta_L=sum(c.target.size.literals-len(row) for row,_,c in blocks)
    predicted=CNFSize(problem.nvars+extra_count+s,len(problem.clauses)+delta_m+3*s,
        problem.size.literals+delta_L+6*s)

    def encode(witness):
        witness=tuple(witness)
        if not problem.accepts(witness):raise ValueError('expected a satisfying source assignment')
        values=list(witness)+[False]*extra_count
        for row,slots,codec in blocks:
            local=tuple(witness[abs(lit)-1]==(lit>0) for lit in row)
            for slot,value in zip(slots,codec.encode(local)):values[slot-1]=value
        return prefix.encode(tuple(values))

    def decode(witness):
        values=prefix.decode(tuple(witness));result=list(values[:problem.nvars])
        for row,slots,codec in blocks:
            local=codec.decode(tuple(values[slot-1] for slot in slots))
            for lit,value in zip(row,local):result[abs(lit)-1]=value==(lit>0)
        result=tuple(result)
        if not problem.accepts(result):raise AssertionError('component reconstruction failed')
        return result

    residual_width=max((min(len(row),3) for i,row in enumerate(problem.clauses) if i not in chosen),default=0)
    target_width=max(residual_width,max((c.target.parameters['k'] for _,_,c in blocks),default=0))
    parameters=dict(n=predicted.variables,m=predicted.clauses,L=predicted.literals,k=target_width,k_bound=None,
        variable_id_bits=max(1,predicted.variables.bit_length()),witness_bits=predicted.variables)
    baseline_excess=s+sum(len(row)-3 for row,_,_ in blocks)
    baseline=CNFSize(problem.nvars+baseline_excess,len(problem.clauses)+3*baseline_excess,
        problem.size.literals+6*baseline_excess)
    legacy=widths==(4,)
    formulas=dict(n='n+b+s',m='m+2*b+3*s',L='L+2*b+6*s') if legacy else dict(
        n='n+sum(N_i-w_i)+s',m='m+sum(M_i-1)+3*s',L='L+sum(L_i-w_i)+6*s')
    counts=Counter(len(row) for row,_,_ in blocks)
    return Reduction('EXP-OR4-COMPONENT' if legacy else 'EXP-OR-COMPONENT','sat','3sat',problem,prefix.target,
        'bijective',predicted,decode,encode,dict(experimental=True,registered=False,selected_clauses=selected,
            isolated_blocks=len(blocks),or4_blocks=counts[4],or5_blocks=counts[5],or6_blocks=counts[6],
            block_widths=dict(counts),residual_excess=s,count_factor=1,objective=objective,
            local_codecs=tuple(dict(width=len(row),name=c.name,cost=c.cost) for row,_,c in blocks),
            source_parameters=problem.parameters,target_parameters=prefix.target.parameters,
            predicted_parameters=parameters,size_formulas=formulas,
            baseline_savings=dict(variables=baseline.variables-predicted.variables,
                                 clauses=baseline.clauses-predicted.clauses,literals=baseline.literals-predicted.literals)))


def recode_isolated_or4(problem: CNF):return _compile(problem,(4,),'clauses')


def recode_isolated_clauses(problem: CNF,*,objective='clauses'):
    """Use the isolated portfolio for every width >=4; preserve all free bits.

    Local target costs (N_i,M_i,L_i), input widths w_i, residual excess s:
      N=n+sum(N_i-w_i)+s; M=m+sum(M_i-1)+3s; L'=L+sum(L_i-w_i)+6s.
    All rank operations are polynomial in their bit widths. Shared clauses use
    the original full-iff prefix construction. No target models are enumerated.
    """
    return _compile(problem,None,objective)
