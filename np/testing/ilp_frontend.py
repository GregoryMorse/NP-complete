"""Reusable finite ILP boundary inventory and an independent size/row oracle.

Operational images use the production circuit emitter; truth uses integer dot
products. Complete target truth tables, complete model sets, selected target
worlds and cost-only huge headers are deliberately separate evidence scopes.
"""
from itertools import product

from np.classic import BinaryILP, ilp_to_cnf, signed_bits
from np.circuits import CircuitCNF
from np.encodings.weighted_rows import blocks


def cases():
    result=[];seen=set()

    def add(n,matrix,rhs,label,scope='auto'):
        matrix=tuple(map(tuple,matrix));rhs=tuple(rhs)
        key=n,matrix,rhs,scope
        if key in seen:return
        seen.add(key)
        result.append(dict(id=f'ilp/{len(result):04d}',n=n,matrix=[list(row) for row in matrix],
                           rhs=list(rhs),label=label,scope=scope))

    for n in range(4):
        alphabet=range(-2,3) if n<=2 else range(-1,2)
        for row in product(alphabet,repeat=n):
            lo=sum(a for a in row if a<0);hi=sum(a for a in row if a>0)
            for rhs in range(lo-1,hi+2):add(n,[row],[rhs],'complete-small-single-row')
    for n in range(7):
        add(n,[],[],'free-source-coordinates')
        add(n,[(0,)*n],[0],'zero-vacuous')
        add(n,[(0,)*n],[-1],'zero-impossible')
        for rhs in range(-1,n+2):add(n,[(1,)*n],[rhs],'unit-threshold-boundaries')
    for row in [(1,2,3),(-1,2,-3),(2,2,1),(0,5,-2),(1,0,0,-3),(2,3,-1,0)]:
        lo=sum(a for a in row if a<0);hi=sum(a for a in row if a>0)
        for rhs in range(lo-1,hi+2):add(len(row),[row],[rhs],'weighted-thresholds')
    for a,b in [(1,1),(2,2),(3,1),(7,1),(8,0),(15,1),(16,0)]:
        for row in ((a,b),(-a,b),(a,-b),(-a,-b)):
            lo=sum(x for x in row if x<0);hi=sum(x for x in row if x>0)
            for rhs in sorted({lo-1,lo,lo+(hi-lo)//2,hi-1,hi,hi+1}):
                add(2,[row],[rhs],'power-of-two-mass-and-bound')

    arithmetic=[((1,1,1),1),((-1,2,-1),-1),((2,1,1),1)]
    direct=[((-1,0,0),-1),((1,-1,1),1),((0,0,0),0)]
    for ar in arithmetic:
        for cl in direct:
            for rows in ((ar,cl),(cl,ar),(ar,cl,ar),(ar,ar,cl)):
                add(3,[row for row,rhs in rows],[rhs for row,rhs in rows],'interleaved-mixed-rows')
        add(3,[ar[0],(0,0,0)],[ar[1],-1],'impossible-after-arithmetic')
        add(3,[(0,0,0),ar[0]],[-1,ar[1]],'impossible-before-arithmetic')
    add(3,[(1,0,0),(-1,0,0),(1,1,1)],[0,-1,1],'contradictory-beside-arithmetic')
    cube=[]
    for signs in product((-1,1),repeat=3):
        row=tuple(-sign for sign in signs);rhs=sum(sign<0 for sign in signs)-1
        cube.append((row,rhs))
    add(3,[r for r,b in cube],[b for r,b in cube],'all-eight-ternary-clauses')
    for omitted in range(8):
        chosen=cube[:omitted]+cube[omitted+1:]
        add(3,[r for r,b in chosen],[b for r,b in chosen],'seven-ternary-clauses')
    for n in (4,5,6):
        for signs in ((1,)*n,(-1,)*n,tuple(1 if i%2 else -1 for i in range(n))):
            cl=tuple(-s for s in signs);rhs=sum(s<0 for s in signs)-1
            add(n,[cl],[rhs],'long-prefix-clause')
            ar=(1,1,1)+(0,)*(n-3)
            add(n,[cl,ar],[rhs,1],'long-clause-before-arithmetic')
            add(n,[ar,cl],[1,rhs],'long-clause-after-arithmetic')
    for width in (65,128,129):
        high=1<<(width-1)
        add(1,[(high,)], [high-1],'wide-positive-coefficient')
        add(1,[(-high,)],[-1],'wide-negative-coefficient')
    add(2,[(1<<127,-(1<<126))],[1<<125],'wide-signed-sum')
    for n in ((1<<127)-1,(1<<128)-2,(1<<128)-1):
        add(n,[],[],'huge-header-no-enumeration','cost')
    return result


def instance(case):
    return BinaryILP(case['n'],tuple(map(tuple,case['matrix'])),tuple(case['rhs']),
                     signed_bits(a for row in case['matrix'] for a in row),signed_bits(case['rhs']))


def row_info(row,rhs,prefer_direct):
    degree=sum(a for a in row if a>0)-rhs
    mass=sum(abs(a) for a in row)
    bound=rhs+sum(-a for a in row if a<0)
    light=sum(abs(a) for a in row if abs(a)<max(degree,0))
    classification='vacuous' if degree<=0 else 'impossible' if degree>mass else 'clause' if light<degree else 'arithmetic'
    kind=classification if classification in ('vacuous','impossible') or prefer_direct else 'arithmetic'
    clause=tuple(i+1 if a<0 else -i-1 for i,a in enumerate(row) if abs(a)>=degree) if kind=='clause' else ()
    width=mass.bit_length() if mass else 1
    return dict(degree=degree,total_weight=mass,normalized_bound=bound,light_weight=light,
                classification=classification,kind=kind,q=sum(a!=0 for a in row),width=width,
                clause=list(clause),bound=max(bound,0),zeros=width-max(bound,0).bit_count()
                if 0<=bound<2**width else 0)


def parameters(case,prefer_direct,width_three,division=False):
    info=[row_info(row,rhs,prefer_direct) for row,rhs in zip(case['matrix'],case['rhs'])]
    impossible=any(row['kind']=='impossible' for row in info)
    if impossible:return dict(N=int(division),M=1,L=0,K=0,delta=0,A=0,T=0,G=0,Z=0,C=0,H=0,S=0,impossible=True,rows=info)
    A=T=G=Z=C=H=S=0;maximum=0;delta=0
    for row in info:
        if row['kind']=='vacuous':continue
        if row['kind']=='clause':
            h=len(row['clause']);s=max(h-3,0) if width_three else 0
            C+=1;H+=h;S+=s;maximum=max(maximum,min(h,3) if width_three else h)
        else:
            delta=1;A+=(row['q']-1 if prefer_direct else row['q'])*row['width']
            T+=row['q']-1 if prefer_direct else 0
            G+=max(row['width']-1,0);Z+=row['zeros'];maximum=max(maximum,3)
            if prefer_direct and (row['width']<2 or row['q']<2):
                raise AssertionError('general default rows need two terms and two bits')
    return dict(N=case['n']+delta+3*A-2*T+G+S+division,M=delta+10*A-6*T+3*G+Z+C+3*S,
                L=delta+30*A-20*T+7*G+2*Z+H+6*S,K=maximum,delta=delta,A=A,T=T,G=G,Z=Z,C=C,H=H,S=S,
                impossible=False,rows=info)


def native(case,prefer_direct,width_three):
    p=instance(case)
    reduction=ilp_to_cnf(p,width_three=width_three,encoding='clausal' if prefer_direct else 'arithmetic')
    plan=blocks(p,'clausal' if prefer_direct else 'arithmetic')
    if plan is None:return p,reduction,None
    c=CircuitCNF(p.nvars,width_three=width_three,constant=any(row.clause is None for row in plan))
    for row in plan:
        if row.clause is not None:c.clause(row.clause);continue
        if prefer_direct:
            from np.encodings.weighted_words import emit
            word=emit(c,row.terms,row.width,addition='modular')
        else:
            word=(c.false,)*row.width
            for literal,coefficient in row.terms:
                addend=tuple(literal if coefficient>>i&1 else c.false for i in range(row.width))
                word=c.add_words(word,addend)
        c.at_most_constant(word,row.bound)
    if c.finish()!=reduction.target:raise AssertionError('operational fixture must match the actual reduction')
    return p,reduction,c


def accepts(case,bits):
    return all(sum(a*bit for a,bit in zip(row,bits))<=rhs for row,rhs in zip(case['matrix'],case['rhs']))


def target_codes(n,images):
    if n<=10:return range(2**n)
    positions=sorted({0,max(n-1,0),max(n-2,0),*range(min(n,6)),*(i*n//8 for i in range(8))})
    result={0,2**n-1,*images}
    result.update(u^(1<<i) for u in images for i in positions if i<n)
    return sorted(result)
