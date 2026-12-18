"""Independent finite-field counts and encoding checks on retired regression inputs."""
from collections import defaultdict
from itertools import product,combinations
import json
import sys
from .inspect_cnf import PANEL,PARITY,cnf,sha


def audit(rows,n,family):
    edges={frozenset(c) for c in rows if len(c)==2}
    triples=defaultdict(list)
    for c in rows:
        if len(c)==3:
            triples[tuple(sorted(map(abs,c)))].append(c)
    if family=="binary-tree-parity":
        basis={}
        partial=0
        for key,cs in triples.items():
            assert len(cs) in (3,4)
            signs={sum(l<0 for l in c)%2 for c in cs}
            assert len(signs)==1
            parity=signs.pop()
            if len(cs)==3:
                partial+=1
                missing,=({frozenset(s*v for s,v in zip(ss,key)) for ss in product((-1,1),repeat=3)
                           if ss.count(-1)%2==parity}-{frozenset(c) for c in cs})
                assert any(frozenset(p) in edges for p in combinations(missing,2))
            lhs=sum(1<<v for v in key)
            rhs=1-parity
            while lhs:
                pivot=(lhs&-lhs).bit_length()-1
                if pivot not in basis:
                    basis[pivot]=lhs,rhs
                    break
                x,y=basis[pivot]
                lhs^=x
                rhs^=y
            else:
                assert rhs==0
        free=sorted(set(range(1,n+1))-basis.keys())
        assert len(free)<=10
        models=0
        for bits in product(range(2),repeat=len(free)):
            a=sum(b<<v for b,v in zip(bits,free))
            for v,(x,y) in sorted(basis.items(),reverse=True):
                a |= (((a&x).bit_count()^y)&1)<<v
            models+=all(any((a>>abs(l))&1 == (l>0) for l in c) for c in rows)
        return dict(rank=len(basis),subsumed=partial,free=len(free),models=models)
    if family=="linear-equations":
        cells=[c for c in rows if len(c)==3]
        position={l:(i,j) for i,c in enumerate(cells) for j,l in enumerate(c)}
        assert set(position)==set(range(1,n+1)) and n==3*len(cells)
        assert edges=={frozenset((-x,-y)) for c in cells for x,y in combinations(c,2)}
        assert all(len(c) in (2,3,4) for c in rows)
        banned=defaultdict(set)
        for c in rows:
            if len(c)!=4:
                continue
            key,values=zip(*sorted(position[-l] for l in c))
            assert len(set(key))==4
            banned[key].add(values)
        basis={}
        for key,points in banned.items():
            assert len(points)==54
            def dot(coeff,v):
                return sum(x*y for x,y in zip(coeff,v))%3
            # Find a normal for which no forbidden tuple lies on the plane.
            (coef,b),=[(a,b) for a in product((1,),(1,2),(1,2),(1,2)) for b in range(3)
                       if all(dot(a,v)!=b for v in points)]
            row=dict(zip(key,coef))
            while row:
                x=min(row)
                k=row[x]
                if x not in basis:
                    basis[x]={j:k*v%3 for j,v in row.items()},k*b%3
                    break
                prev,rhs=basis[x]
                for j,v in prev.items():
                    row[j]=(row.get(j,0)-k*v)%3
                    if not row[j]:
                        del row[j]
                b=(b-k*rhs)%3
            else:
                assert b==0
        d=len(cells)-len(basis)
        return dict(cells=len(cells),planes=len(banned),rank=len(basis),free=d,models=3**d)
    if family=="xor-shifting":
        gates=0
        for cs in triples.values():
            if len(cs)==1:
                c=cs[0]
                gates+=any(all(frozenset((-x,-y)) in edges for y in c if x!=y) for x in c)
        return dict(binary_backed_gates=gates)
    if family=="equivalence-chain-principle":
        cells=[c for c in rows if len(c)==7]
        complete=sum(all(frozenset((-a,-b)) in edges for a,b in combinations(c,2)) for c in cells)
        return dict(exact_one_rows=complete,all_negative_binaries=len(edges))
    return {}


if __name__=="__main__":
    data={}
    for c in json.loads((PANEL/f"inputs{int(sys.argv[1])}.json").read_bytes())["instances"]:
        if c["family"] not in PARITY-{"or_randxor"}:
            continue
        src=cnf(c["gbd"])
        if sha(src)!=c["sha256"]:
            raise ValueError("input changed")
        rows=[tuple(map(int,s.split()[:-1])) for s in src.read_text().splitlines() if s and s[0] not in "cp"]
        data[c["family"]]=audit(rows,c["n"],c["family"])
    print(json.dumps(data,indent=2))
