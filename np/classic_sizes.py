"""Pre-emission integer accounting for the ranks 6--10 constructions.

No constructor or solver is called. Extra shape statistics (coefficient rows,
normalized clause arities, column frequencies) are necessary, documented inputs
to the formulas; n,m,k alone cannot determine these output sizes.
"""
from math import comb
from collections import Counter
from .formulas import _cnf_spec
from .encodings.subset_policy import ilp_plan
from .encodings.subset_masks import choose_mask, shape

FUNCTIONS=('cnf_to_ilp','ilp_to_cnf','subset_duality','subset_to_ilp','subset_to_cnf',
           'threecnf_to_independent_set','threecnf_to_exact_cover','exact_cover_to_cnf','exact_cover_to_ilp')


def bits(values):return max((1+(x if x>=0 else ~x).bit_length() for x in values),default=1)


def environment(entry,p):
    fn=entry['function'];options=entry.get('options',{})
    e={}
    if fn=='cnf_to_ilp':
        rows=[[c.count(-i)-c.count(i) for i in range(1,p.nvars+1)] for c in p.clauses]
        rhs=[sum(x<0 for x in c)-1 for c in p.clauses]
        e.update(N=p.nvars,M=len(rows),NZ=sum(a!=0 for r in rows for a in r),BA=bits(a for r in rows for a in r),BR=bits(rhs))
    elif fn=='ilp_to_cnf':
        active=[];clauses=[];false=False
        encoding=options.get('encoding','clausal');three=options.get('width_three',False)
        if type(encoding) is not str or encoding not in ('clausal','arithmetic'):
            raise ValueError('unknown weighted-row encoding')
        for row,rhs in zip(p.matrix,p.rhs):
            total=sum(abs(a) for a in row);bound=rhs+sum(-a for a in row if a<0)
            false|=bound<0
            if 0<=bound<total:
                degree=total-bound
                light=sum(abs(a) for a in row if abs(a)<degree)
                if encoding=='clausal' and light<degree:
                    clauses.append(sum(abs(a)>=degree for a in row))
                else:active.append((sum(a!=0 for a in row),total.bit_length(),bound))
        A=sum((q-1 if encoding=='clausal' else q)*w for q,w,b in active)
        T=sum(q-1 for q,w,b in active) if encoding=='clausal' else 0
        G=sum(w-1 for q,w,b in active);Z=sum(w-b.bit_count() for q,w,b in active);delta=int(bool(active))
        C=len(clauses);H=sum(clauses);S=sum(max(h-3,0) for h in clauses) if three else 0
        K=max([3 if active else 0]+[min(h,3) if three else h for h in clauses])
        e.update(N=0 if false else p.nvars+delta+3*A-2*T+G+S,M=1 if false else delta+10*A-6*T+3*G+Z+C+3*S,
                 LT=0 if false else delta+30*A-20*T+7*G+2*Z+H+6*S,K=0 if false else K,
                 A=A,T=T,G=G,Z=Z,delta=delta,C=C,H=H,S=S)
    elif fn.startswith('subset_'):
        n=p.graph.nvertices;m=len(p.graph.edges);cover=p.kind=='vertex-cover'
        q=comb(n,2)-m if p.kind=='clique' else m;k=p.threshold
        e.update(n_s=n,m_s=m,k_s=k,q=q)
        if fn=='subset_duality':
            target=options['target_id'];flip=(p.kind=='clique')!=(target=='clique');negate=cover!=(target=='vertex-cover')
            kt=n-k if negate else k
            e.update(N=n,E=comb(n,2)-m if flip else m,KT=kt,BK=bits((kt,)))
        elif fn=='subset_to_ilp':
            plan=ilp_plan(n,q,k,cover,options.get('compact',True),options.get('encoding','payload'))
            mask=choose_mask(p,plan,options.get('mask_strategy','checked-greedy'))
            if plan.resolution=='false':e.update(N=0,M=1,NZ=0,BA=1,BR=1)
            elif plan.resolution=='unique':e.update(N=0,M=0,NZ=0,BA=1,BR=1)
            else:
                active=int(plan.keep_cardinality)
                t,inside,outside=shape(p,plan.flipped_prefix,mask)
                e.update(T=t,q11=inside,q00=outside)
                e.update(N=n,M=q+active,NZ=2*q+active*n,
                    BA=2 if (active and (cover and t<n or not cover and t>0) or
                        cover and q>outside or not cover and q>inside) else 1,
                    BR=max(2 if (inside if cover else outside)>0 else 1,
                        bits((k-t if cover else t-k,)) if active else 1))
        else:
            bound = k if cover else n-k
            active = 0 < bound < n
            width = n.bit_length()
            additions = n * width if active else 0
            comparator = width - 1 if active else 0
            zero_digits = width - bound.bit_count() if active else 0
            constant = int(active)
            e.update(A=additions, G=comparator, Z=zero_digits, delta=constant)
            if bound <= 0:
                e.update(N=0, M=int(bound < 0 or q > 0), LT=0, K=0)
            else:
                e.update(N=n+constant+3*additions+comparator,
                         M=q+constant+10*additions+3*comparator+zero_digits,
                         LT=2*q+constant+30*additions+7*comparator+2*zero_digits,
                         K=3 if active else 2 if q else 0)
    elif fn.startswith('threecnf_to_'):
        # Independently normalize, without using the gadget's local-choice list.
        clauses={frozenset(c) for c in p.clauses if all(-x not in c for x in c)}
        u=sum(len(c)==1 for c in clauses);b=sum(len(c)==2 for c in clauses);c=sum(len(c)==3 for c in clauses)
        occurrences=[sum(i in (abs(x) for x in clause) for clause in clauses) for i in range(1,p.nvars+1)]
        false=frozenset() in clauses;n=p.nvars
        if fn=='threecnf_to_independent_set':e.update(N=0 if false else 2*n+u+3*b+7*c,E=0 if false else n+u+9*b+42*c,KT=1 if false else n+u+b+c)
        else:
            e.update(U=1 if false else n+3*u+5*b+7*c,T=0 if false else 2*n+u+3*b+7*c,
                     I=0 if false else 2*n+4*u+13*b+34*c,
                     SM=0 if false or not(n or clauses) else max(1+max(occurrences,default=0),1+max(map(len,clauses),default=0)),
                     FM=0 if false else max(2 if n else 0,7 if c else 3 if b else 0),NE=0)
        e.update(u=u,b=b,c=c)
        if fn=='threecnf_to_independent_set':e['BK']=bits((e['KT'],))
    elif fn=='exact_cover_to_ilp':
        counts=Counter(i for row in p.sets for i in row)
        if len(counts)!=p.universe:
            e.update(N=0,M=1,NZ=0,BA=1,BR=1)
        else:
            pair_columns=sum(d>1 for d in counts.values())
            width=1+int(pair_columns>0)
            e.update(N=len(p.sets),M=p.universe+pair_columns,NZ=sum(d*(1+(d>1)) for d in counts.values()),
                     BA=width,BR=width)
    elif fn=='exact_cover_to_cnf':
        three=options.get('width_three',False);encoding=options.get('encoding','auto');G=M=L=K=0
        counts=Counter(i for row in p.sets for i in row)
        if len(counts)!=p.universe:
            return dict(N=0,M=1,LT=0,K=0,G=0)
        for d in counts.values():
            counter=(three or encoding=='counter' or encoding=='auto' and d>=7) and d>=4
            if counter:
                G+=d-3;M+=4*d-8;L+=9*d-18;K=max(K,3)
            else:
                M+=1+comb(d,2);L+=d*d;K=max(K,d)
        e.update(N=len(p.sets)+G,M=M,LT=L,K=K,G=G)
    else:raise ValueError(fn)
    return e


def destination(entry):
    fn=entry['function']
    if fn in ('ilp_to_cnf','subset_to_cnf','exact_cover_to_cnf'):return _cnf_spec('N','M','K','LT')
    if fn in ('cnf_to_ilp','subset_to_ilp','exact_cover_to_ilp'):
        return dict(n='N',m='M',nnz='NZ',b_A='BA',b_rhs='BR',integer_payload_bits='N*M*BA+M*BR',signed=True,representation="'dense'",witness_bits='N')
    if fn in ('subset_duality','threecnf_to_independent_set'):
        kind=entry.get('options',{}).get('target_id','independent-set')
        return dict(n_v='N',m_e='E',k='KT',b_k='BK',kind=repr(kind),threshold_semantics=repr('at_most' if kind=='vertex-cover' else 'at_least'),vertex_id_bits='max(1,bit_length(N-1))',witness_bits='N')
    return dict(u='U',t='T',I='I',s_max='SM',n_empty='NE',f_max='FM',element_id_bits='max(1,bit_length(U-1))',set_id_bits='max(1,bit_length(T-1))',indexed_sets=True,witness_bits='T')


DEFINITIONS={
 'cnf_to_ilp':{'N':'n_s','M':'m_s','NZ':'number of nonzero signed occurrence differences A[j,i]=occ(-i,Cj)-occ(i,Cj)', 'BA':'minimal signed width of A (>=1)','BR':'minimal signed width of rhs[j]=negative_occurrences(Cj)-1'},
 'ilp_to_cnf':{'row_normalization':'Cj=sum(abs(a_ji)); Tj=rhs_j+sum(-a_ji for a_ji<0); active iff 0<=Tj<Cj; qj=nnz(row); Wj=bit_length(Cj); dj=Cj-Tj',
 'clausal recognition':'In clausal mode, an active row is one clause iff sum(abs(a_ji) for abs(a_ji)<dj)<dj. Its hj literals are +i for a_ji<0 and -i for a_ji>0, restricted to abs(a_ji)>=dj. Arithmetic mode retains the old reference for every active row.',
 'A':'clausal default: sum_arithmetic((qj-1)*Wj); arithmetic reference: sum_arithmetic(qj*Wj)',
 'T':'clausal default: sum_arithmetic(qj-1); arithmetic reference: 0. Every default general row has Wj>=2 and qj>=2; hence A>=2*T.',
 'G':'sum_arithmetic(Wj-1)','Z':'sum_arithmetic(Wj-popcount(Tj))','delta':'1 iff at least one arithmetic row',
 'C':'number of direct clauses','H':'sum_direct(hj)','S':'sum_direct(max(hj-3,0)) in width-three mode, otherwise 0',
 'N':'if any Tj<0: 0; otherwise n_s+delta+3*A-2*T+G+S','M':'if any Tj<0: 1; otherwise delta+10*A-6*T+3*G+Z+C+3*S','LT':'if any Tj<0: 0; otherwise delta+30*A-20*T+7*G+2*Z+H+6*S',
 'K':'False:0; otherwise max(3 if any arithmetic row else 0, max_direct(min(hj,3) in width-three mode or hj raw), default 0) '},
 'subset_duality':{'N':'n_v_s','E':'choose(N,2)-m_e_s iff exactly one domain is clique, otherwise m_e_s','KT':'N-k_s iff exactly one domain is vertex-cover, otherwise k_s','BK':'minimal signed width of KT'},
 'subset_to_ilp':{'q':'choose(n_v_s,2)-m_e_s for clique, else m_e_s',
    'resolution':'Cover k<0 or noncover k>n is false; cover k=0 or noncover k=n is unique iff q=0, false otherwise; other cases retain rows. Both encodings use the same compact boundary cases. compact=False retains the literal identity-row reference; encoding=identity retains the old compact reference. Both references are unregistered.',
    'resolved false':'N=0,M=1,NZ=0,BA=BR=1; one empty row with RHS -1',
    'resolved unique':'N=M=NZ=0,BA=BR=1; reconstruct all-false cover witness or all-true noncover witness (empty at n=0)',
    'A':'ordinary row case: cardinality row present iff cover k<n or noncover k>0; raw reference always A=1',
    'selection':'The prefix reference is improved by two minimum-current-degree independent hints with ascending/descending label ties. When a retained-cardinality nonempty-conflict prefix has a positive edge RHS, propose k independent vertices for cover, or the complement of n-k independent vertices otherwise. Accept only a strictly Boolean exact-k mask with no positive edge RHS; otherwise keep the prefix. Constants and cardinality-only regimes retain their proved policy. mask_strategy=prefix retains the unregistered reference.',
    'T':'selected-mask cardinality; a successful proposal has T=k. Otherwise use prefix size: raw or identity reference and resolved cases 0. With A=1 and q=0, payload or one-unit gap uses n for cover / 0 otherwise; other kept-cardinality cases use k. With A=0 use n for noncover q>0, else 0.',
    'q11':'conflict pairs wholly inside the actual selected mask; source edges there for cover/independent set, choose(T,2) minus those edges for clique',
    'q00':'conflict pairs wholly outside the actual selected mask; source edges there for cover/independent set, choose(n-T,2) minus those edges for clique',
    'N':'row case n_v_s; resolved cases 0','M':'row case q+A; false 1; unique 0',
    'NZ':'row case 2*q+A*N; resolved 0',
    'BA':'row case 2 iff (A=1 and (T<n for cover or T>0 otherwise)) or (q>q00 for cover or q>q11 otherwise), else 1; resolved 1',
    'BR':'row case max(2 if (q11>0 for cover or q00>0 otherwise) else 1, signed_width(k-T for cover or T-k otherwise) if A=1 else 1); resolved 1'},
 'subset_to_cnf':{'q':'nonedge count for clique, edge count otherwise','B':'k_s for cover, n_v_s-k_s otherwise','W':'bit_length(n_v_s)','active':'0<B<n_v_s','A':'n_v_s*W if active, else 0','G':'W-1 if active, else 0','Z':'W-popcount(B) if active, else 0','delta':'int(active)','N':'B<=0:0; otherwise n_v_s+delta+3*A+G','M':'B<0 or (B=0 and q>0):1; B=0 and q=0:0; otherwise q+delta+10*A+3*G+Z','LT':'B<=0:0; otherwise 2*q+delta+30*A+7*G+2*Z','K':'B<=0:0; active:3; q>0:2; otherwise:0'},
 'threecnf_to_independent_set':{'normalization':'remove repeated literals, tautologies and duplicate clauses, retain declared variables; u,b,c = normalized counts of widths 1,2,3','N':'empty clause:0; otherwise 2*n_s+u+3*b+7*c','E':'empty clause:0; otherwise n_s+u+9*b+42*c','KT':'empty clause:1; otherwise n_s+u+b+c','BK':'minimal signed width of KT'},
 'threecnf_to_exact_cover':{'normalization':'u,b,c normalized clause counts as S01; Dmax maximum variable occurrence count; wmax maximum clause width','U':'empty clause:1; otherwise n_s+3*u+5*b+7*c','T':'empty clause:0; otherwise 2*n_s+u+3*b+7*c','I':'empty clause:0; otherwise 2*n_s+4*u+13*b+34*c','SM':'empty target row list:0; otherwise max(1+Dmax,1+wmax)','FM':'empty clause:0; otherwise max(2 if n_s>0 else 0,7 if c>0 else 3 if b>0 else 0)','NE':'0'},
 'exact_cover_to_ilp':{'omitted':'the distinct stored element count is below u_s',
    'p':'number of elements with frequency d_i>=2','N':'0 if omitted, else t_s','M':'1 if omitted, else u_s+p',
    'NZ':'0 if omitted, else sum_i(d_i*(1+[d_i>=2]))','BA':'2 iff not omitted and p>0, else 1',
    'BR':'same as BA'},
 'exact_cover_to_cnf':{'omitted':'the distinct stored element count is below u_s',
    'd_i':'source column frequencies; empty rows retain input variables in the live case',
    'direct column':'Raw CNF: G=0,M=1+choose(d_i,2),L=d_i^2,k=d_i. For 3CNF with d_i>=4 use the terminal-three form below; smaller columns use raw direct.',
    'counter column d>=4':'G=d-3; M=4d-8; L=9d-18; k=3; d<4 uses direct',
    'auto':'minimum literal count among the two local encodings: counter d>=7 raw; terminal-three form in 3CNF for d>=4 in every mode',
    'N':'0 if omitted, else t_s+sum(G_i)','M':'1 if omitted, else sum(M_i)',
    'LT':'0 if omitted, else sum(L_i)','K':'0 if omitted, else max(k_i), default 0'}
}


def spec(entry):
    return dict(id=entry['id'],source=entry['source'],target=entry['target'],counting='bijective',
                definitions=DEFINITIONS[entry['function']],cases=[dict(condition='all valid source instances',destination=destination(entry))],
                fiber_per_source_witness='1',optimality_status='explicit_baseline_not_global_literature_optimum',
                predictor='np.classic_sizes.environment',evidence='CHECKED_MASKS.md; SUBSET_POLARITY.md; tests/test_checked_masks.py; tests/test_ilp_polarity.py' if entry['function']=='subset_to_ilp' else 'CLASSIC.md; tests/test_classic.py')


def predict(entry,p):
    from .formulas import _expression
    env=environment(entry,p);result={}
    for key,value in destination(entry).items():
        result[key]=_expression(value,env) if isinstance(value,str) else value
        env[key+'_t']=result[key]
    return result
