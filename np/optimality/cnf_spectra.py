"""Exact support spectra for small CNFs, separate from port-preserving gadgets.

Signatures overapproximate feasible signs, so a complete exclusion is sound
without trusting a synthesized gadget or a fixed auxiliary-variable bound.
The mathematical support/unit bridge is documented separately.
"""
from dataclasses import dataclass
from itertools import combinations, combinations_with_replacement, product
from math import comb


@dataclass(frozen=True)
class ThreeCubeProfile:
    a: int
    b: int
    c: int
    ab: int
    ac: int
    bc: int
    t: int
    compatible_ab: bool
    compatible_ac: bool
    compatible_bc: bool

    def __post_init__(self):
        sizes=(self.a,self.b,self.c,self.ab,self.ac,self.bc,self.t)
        flags=(self.compatible_ab,self.compatible_ac,self.compatible_bc)
        if any(type(x) is not int or not 0<=x<=3 for x in sizes):
            raise ValueError('width-three profile sizes must lie in 0..3')
        if any(type(x) is not bool for x in flags):
            raise ValueError('compatibility flags must be Boolean')
        a,b,c,ab,ac,bc,t=sizes
        if min(t,ab-t,ac-t,bc-t,a-ab-ac+t,b-ab-bc+t,c-ac-bc+t)<0:
            raise ValueError('negative support Venn region')
        if any(overlap==0 and not flag for overlap,flag in zip((ab,ac,bc),flags)):
            raise ValueError('disjoint partial assignments are compatible')

    @property
    def union(self):
        return self.a+self.b+self.c-self.ab-self.ac-self.bc+self.t

    def count(self):
        a,b,c,ab,ac,bc=self.a,self.b,self.c,self.ab,self.ac,self.bc
        p,q,r=self.compatible_ab,self.compatible_ac,self.compatible_bc
        u=self.union
        return (2**u-2**(u-a)-2**(u-b)-2**(u-c)
                +int(p)*2**(u-(a+b-ab))+int(q)*2**(u-(a+c-ac))
                +int(r)*2**(u-(b+c-bc))-int(p and q and r))


def profiles():
    for sizes in product(range(4),repeat=7):
        for flags in product((False,True),repeat=3):
            try: yield ThreeCubeProfile(*sizes,*flags)
            except ValueError: pass


def profile_from_clauses(rows):
    if len(rows)!=3:
        raise ValueError('three normalized clauses required')
    requirements=[]
    for row in rows:
        if len(row)>3 or any(type(x) is not int or x==0 for x in row) or len({abs(x) for x in row})!=len(row):
            raise ValueError('distinct-variable normalized width-three clauses required')
        requirements.append({abs(x):x<0 for x in row})
    a,b,c=requirements
    pair=lambda x,y:all(x[v]==y[v] for v in x.keys() & y.keys())
    return ThreeCubeProfile(len(a),len(b),len(c),len(a.keys() & b.keys()),
        len(a.keys() & c.keys()),len(b.keys() & c.keys()),len(a.keys() & b.keys() & c.keys()),
        pair(a,b),pair(a,c),pair(b,c))


def clauses(n,max_width=3):
    yield ()
    for width in range(1,min(n,max_width)+1):
        for variables in combinations(range(1,n+1),width):
            for signs in product((-1,1),repeat=width):
                yield tuple(v*s for v,s in zip(variables,signs))


def masks(n,rows):
    return tuple(sum(1<<u for u in range(1<<n)
        if any(bool(u & (1<<(abs(lit)-1)))==(lit>0) for lit in row)) for row in rows)


def three_clause_certificate(modulus=31):
    if type(modulus) is not int or modulus<3 or modulus%2==0:
        raise ValueError('odd integer modulus >=3 required for unused-bit lifting')
    cases=tuple(profiles())
    values=sorted({p.count() for p in cases})
    if any(v>0 and v%modulus==0 for v in values):
        raise ValueError('a positive multiple occurs in the signature superset')
    return dict(scope='three normalized width-at-most-three clauses, arbitrary declared universe',
        modulus=modulus,profiles=len(cases),union_bound=9,count_spectrum=values,
        compatibility_scope='superset, including unrealizable sign combinations')


def four_binary_certificate(modulus=31):
    if type(modulus) is not int or modulus<3 or modulus%2==0:
        raise ValueError('odd integer modulus >=3 required for unused-bit lifting')
    rows=tuple(row for row in clauses(8,2) if len(row)==2)
    truth=masks(8,rows)
    spectrum=set();checked=0
    for i,j,k,l in combinations_with_replacement(range(len(rows)),4):
        spectrum.add((truth[i]&truth[j]&truth[k]&truth[l]).bit_count())
        checked+=1
    if checked!=comb(len(rows)+3,4):
        raise AssertionError('incomplete four-row multiset enumeration')
    if any(v>0 and v%modulus==0 for v in spectrum):
        raise ValueError('a positive multiple occurs in the four-binary spectrum')
    return dict(scope='four normalized binary clauses, declared universe eight',modulus=modulus,
        clauses=len(rows),formulas=checked,count_spectrum=sorted(spectrum),
        variable_bound_reason='at most eight used variables; unused bits give powers of two')


def two_clause_certificate(modulus):
    if type(modulus) is not int or modulus<3 or modulus%2==0:raise ValueError('odd modulus >=3 required')
    rows=tuple(clauses(6));truth=masks(6,rows)
    spectrum={64}|{m.bit_count() for m in truth}|{(a&b).bit_count() for a,b in combinations_with_replacement(truth,2)}
    if any(v>0 and v%modulus==0 for v in spectrum):raise ValueError('a positive multiple occurs')
    return dict(modulus=modulus,declared_variables=6,normalized_clauses=len(rows),formulas=1+len(rows)+comb(len(rows)+1,2),count_spectrum=sorted(spectrum))
