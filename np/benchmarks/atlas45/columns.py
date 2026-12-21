"""Certified bounded column normalization and a separate all-outputs challenge."""
from collections import defaultdict, Counter
from itertools import product
from pathlib import Path
import json
import subprocess
import tempfile
from time import perf_counter as clock
from np.benchmarks.atlas33.strict import clauses, unit, steps
from np.benchmarks.atlas44.original import Original
from np.native_sat.bench import verify_lrat, checker
from np.native_sat.build import sha
from .inputs import MULTIPLIERS, cases


def assignments(xs):
    return product((0,1), repeat=len(xs))


def blocker(xs, bits):
    return tuple(-x if b else x for x,b in zip(xs,bits,strict=True))


class Normalize:
    def __init__(self,n,rows):
        self.n = n
        self.orig = Original(rows)
        self.m = len(rows)
        self.records = []
        self.eqs = []
        self.functions = {}
        self.cells = []
        self.rejected = 0

    def add(self,r,h,definition=False):
        self.records.append((tuple(r),tuple(h),definition))
        return self.m+len(self.records)

    def function(self,xs,bit):
        # Canonical signed multiset and weight. Each contrary RAT target
        # disagrees on at least one leaf, so every resolvent is tautological.
        key = (tuple(sorted(xs)),bit)
        if key in self.functions:
            return self.functions[key]
        self.n += 1
        z = self.n
        ids = {}
        sides = ([],[])
        for values in assignments(key[0]):
            one = (sum(values)>>bit)&1
            r = (z if one else -z,)+blocker(key[0],values)
            i = self.add(r,[-j for j in sides[1-one]],True)
            sides[one].append(i)
            ids[values]=i
        self.functions[key]=z,ids
        return z,ids

    def connect(self,xs,bit,out,observed):
        ref,table = self.function(xs,bit)
        if out==ref:
            return
        order = [xs.index(l) for l in sorted(xs)]
        eq = []
        for sign in (1,-1):
            # Under -out OR ref falsified, either the actual bit is
            # forced false, or the reference bit is forced true.
            claim = (-sign*out,sign*ref)
            def split(values):
                r = claim+blocker(xs[:len(values)],values)
                if len(values)==len(xs):
                    positive = ((sum(values)>>bit)&1)==(sign==1)
                    if positive:
                        hint = table[tuple(values[i] for i in order)]
                    else:
                        hint = observed[values]
                    return self.add(r,[hint])
                return self.add(r,[split(values+(0,)),split(values+(1,))])
            eq.append(split(()))
        self.eqs.append((out,ref,*eq))

    def cell(self,item):
        s,c,*operands=item
        xs=tuple(operands)
        if len(set(map(abs,item)))!=len(item) or len(xs) not in (2,3):
            return False
        proposed=[]
        for values in assignments(xs):
            for bit,out in enumerate((s,c)):
                actual=out if sum(values)&(1<<bit) else -out
                clause=blocker(xs,values)+(actual,)
                hints=self.orig.proof(clause)
                if not hints:
                    return False
                proposed.append((values,bit,clause,hints))
        ids=({}, {})
        for values,bit,r,h in proposed:
            ids[bit][values]=self.add(r,h)
        self.connect(xs,0,s,ids[0])
        self.connect(xs,1,c,ids[1])
        self.cells.append((xs,s,c,ids))
        return True

    def link(self,left,right):
        # s1 must feed the low bit column of the next cell. The two
        # carries both have weight 2. Compress them to bits of weight 2,4.
        u,s,a,one=left
        v,t,b,two=right
        if s not in v and -s not in v:
            return False
        # Complementing all pins preserves the full-adder equation.
        invert = -s in v
        if invert and len(u)!=3:
            return False
        xs = tuple(-x if invert else x for x in u)+tuple(x for x in v if abs(x)!=abs(s))
        a = -a if invert else a
        if len(set(map(abs,(*xs,s,a,t,b))))!=len(xs)+4:
            return False
        ys=[t]
        carry=[]
        for k in range(2 if len(xs)>=4 else 1):
            y,defs=self.function((a,b),k)
            carry.append(defs)
            ys.append(y)
        tables=[{} for y in ys]
        for values in assignments(xs):
            first=tuple(1-w if invert else w for w in values[:len(u)])
            mid=sum(values[:len(u)])%2
            others=iter(values[len(u):])
            second=tuple(mid if abs(x)==abs(s) else next(others) for x in v)
            weights={a:sum(values[:len(u)])//2,b:sum(second)//2}
            for k,y in enumerate(ys):
                hints=[one[0][first],two[0][second]]
                if k:
                    key=tuple(weights[x] for x in sorted((a,b)))
                    hints=[one[1][first],one[0][first],two[1][second],carry[k-1][key]]
                out=y if (sum(values)>>k)&1 else -y
                tables[k][values]=self.add(blocker(xs,values)+(out,),hints)
        for k,y in enumerate(ys):
            self.connect(xs,k,y,tables[k])
        return len(xs)

    def normalize(self,candidates):
        # Prefer direct FA cuts. Keep one verified implementing pair per sum
        # and arity, allowing overlapping views of the same network.
        seen=set()
        for item in candidates:
            key=(abs(item[0]),len(item))
            if key in seen:
                continue
            if self.cell(item):
                seen.add(key)
            else:
                self.rejected+=1
        producers=defaultdict(list)
        counts=Counter()
        for cell in self.cells:
            producers[abs(cell[1])].append(cell)
        for cell in self.cells:
            found=False
            for x in cell[0]:
                for child in producers[abs(x)]:
                    k=self.link(child,cell)
                    if k:
                        counts[k]+=1
                        found=True
                        break
                if found:
                    break
        return dict(half=sum(len(c[0])==2 for c in self.cells),
                    full=sum(len(c[0])==3 for c in self.cells),reject=self.rejected,
                    linked=dict(counts),equivalences=len(self.eqs),definitions=len(self.functions),
                    steps=len(self.records))

    def write(self,path):
        with path.open("w") as f:
            for i,(r,h,_) in enumerate(self.records,self.m+1):
                print(i,*r,0,*h,0,file=f)

    def challenge(self,rows,folder):
        # Second, distinct problem. Move fresh tables into the input and
        # require a disagreement on at least one claimed output. All
        # remaining inferences use RUP. Replay uses an external checker.
        src,proof=folder/"challenge.cnf",folder/"challenge.lrat"
        mapping = {}
        extra=[]
        for i,(r,h,define) in enumerate(self.records,self.m+1):
            if define:
                extra.append(r)
                mapping[i]=self.m+len(extra)
        selectors=[]
        for x,y,_,_ in self.eqs:
            sel=self.n+len(selectors)+1
            extra.extend([(-sel,x,y),(-sel,-x,-y)])
            selectors.append(sel)
        extra.append(selectors)
        with src.open("w") as f:
            print("p cnf",self.n+len(selectors),self.m+len(extra),file=f)
            for batch in (rows,extra):
                for r in batch:
                    print(*r,0,file=f)
        m=self.m+len(extra)
        last=m
        with proof.open("w") as f:
            for i,(r,h,define) in enumerate(self.records,self.m+1):
                if define:
                    continue
                last+=1
                mapping[i]=last
                hints=[j if j<=self.m else mapping[j] for j in h]
                print(last,*r,0,*hints,0,file=f)
            ids=[]
            for j,(sel,(x,y,xy,yx)) in enumerate(zip(selectors,self.eqs,strict=True)):
                first=m-2*(len(selectors)-j)
                print(last+1,-sel,x,0,first,mapping[yx],0,file=f)
                print(last+2,-sel,0,last+1,mapping[xy],first+1,0,file=f)
                last+=2
                ids.append(last)
            print(last+1,0,*ids,m,0,file=f)
        verify_lrat(src,proof,timeout=120)
        return dict(extended_cnf=sha(src),lrat=sha(proof),steps=last+1-m)


def prefix(rows,n,path):
    # Check every step on the original instance, including all opposite
    # targets. The only RAT format here is a fresh truth-table definition.
    db=dict(enumerate(rows,1))
    occ=defaultdict(list)
    counts=Counter()
    with path.open("rb") as f:
        for i,r,h in steps(f,len(rows)):
            if not r or len(set(map(abs,r)))!=len(r):
                raise ValueError("unexpected step")
            if h and h[0]>0:
                unit(r,h,db)
                counts["rup"]+=1
            else:
                if abs(r[0])<=n or tuple(-j for j in occ[-r[0]])!=h:
                    raise ValueError("wrong RAT targets")
                for target in h:
                    if not any(-x in db[-target][1:] for x in r[1:]):
                        raise ValueError("non-tautological RAT resolvent")
                counts["rat"]+=1
            for x in r:
                if abs(x)>n:
                    occ[x].append(i)
            db[i]=r
    return dict(counts)


def run(i):
    c=cases[i]
    from np.benchmarks.blind25.data import cnf
    src=cnf(c["gbd"])
    if sha(src)!=c["sha256"]:
        raise ValueError("input drift")
    rows=list(clauses(src,c))
    begin=clock()
    out=subprocess.check_output(["./cuts",src],timeout=30)
    candidates=[list(map(int,l.split())) for l in out.splitlines()]
    result=Normalize(c["n"],rows)
    stats=result.normalize(candidates)
    with tempfile.TemporaryDirectory(dir=".") as name:
        folder=Path(name)
        proof=folder/"prefix"
        result.write(proof)
        elapsed=clock()-begin
        checked=prefix(rows,c["n"],proof)
        replay=clock()-begin-elapsed
        test=result.challenge(rows,folder)
        return dict(index=i,gbd=c["gbd"],seconds=elapsed,check_seconds=replay,bytes=proof.stat().st_size,
                    prefix=sha(proof),checked=checked,challenge=test,**stats)


if __name__=="__main__":
    from np.benchmarks.atlas08.run import save
    records=[]
    for i in MULTIPLIERS:
        records.append(run(i))
        print(records[-1],flush=True)
    save(Path("columns.json"),dict(source=sha(Path(__file__)),cuts=sha(Path(__file__).with_name("cuts.cpp")),
            binary=sha(Path("cuts")),checker=sha(checker(True)),records=records))
