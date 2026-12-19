"""Independent checks for prefix keys with overlapping payloads."""
from itertools import combinations
from pathlib import Path
import subprocess
import tempfile
import unittest

from np.native_sat.rewrite import run
from np.native_sat.route import BINARIES
from np.tests.test_native_rewrite import encode, models, replay


def instance(k,kind):
    a=[[0]*k for _ in range(k)]
    n=0
    for i,j in combinations(range(k),2):
        n+=1
        a[i][j]=n
        if kind=="directed": n+=1
        a[j][i]=-n if kind=="tournament" else n
    if kind=="ramsey":
        return n,[[s*a[i][j],s*a[j][l],s*a[i][l]] for i,j,l in combinations(range(k),3)
                  for s in (-1,1)]
    rows=[[x for x in r if x] for r in a]
    if kind=="directed":rows+=[[x for x in r if x] for r in zip(*a)]
    return n,rows


def cost(n,arity,moved,passes,width,touched):
    fresh=links=0
    steps=2*touched
    for i in range(1,passes+1):
        w=min(width,i*arity)
        prev=min(width,(i-1)*arity)
        for j in range(i+1,n):
            fresh+=moved+2*w-1
            steps+=4*moved+16*w-11
            if prev:
                fresh+=prev-1
                steps+=10*prev-8
            if j>i+1:
                fresh+=w-1
                steps+=9*w-7
            for extra in (j<n-1,i+1<j<n-1):
                if extra:
                    fresh+=w-1
                    steps+=6*w-5
        links+=(3*w-2)*((n-i-1) if i==passes else 1)
    return fresh,steps,links


def matrix(path):
    rows=[list(map(int,l.split()[:-1])) for l in (path/"matrix").read_text().splitlines()]
    for i,r in enumerate(rows):
        r.insert(i,0)
    return rows


def ordered(b,values,passes,width):
    def bit(x):
        return values[abs(x)-1] == (x>0)

    def key(i,j):
        bits=[]
        for a in range(i):
            bits.append(bit(b[a][j]))
            if abs(b[a][j])!=abs(b[j][a]):
                bits.append(bit(b[j][a]))
        return bits[:width]
    return all(key(i,i)<=key(i,j) for i in range(1,passes+1) for j in range(i+1,len(b)))


@unittest.skipUnless(run.BINARY.is_file(),"build atlas-rewrite first")
class PairTests(unittest.TestCase):
    def setUp(self):
        tmp=tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root=Path(tmp.name)
        self.src=self.root/"in.cnf"
        self.i=0

    def target(self):
        self.i+=1
        return self.root/str(self.i)

    def compile(self,n,rows,seed=3,passes=0,width=0,mode="pairs",skip=False):
        self.src.write_bytes(encode(n,rows,seed=seed))
        clauses=[list(map(int,l.split()[:-1])) for l in self.src.read_text().splitlines()[1:]]
        dst=self.target()
        subprocess.run([run.BINARY,mode,"lrat",self.src,dst,str(passes),str(width)],
                       check=True,timeout=10)
        if skip:
            self.assertFalse((dst/"stats").exists())
            self.assertFalse((dst/"ready").exists())
            return
        a=matrix(dst)
        k=len(a)
        decision=dict(zip(run.DECISION,map(int,(dst/"ready").read_text().split()),strict=True))
        p,w=decision["passes"],decision["width"]
        self.assertEqual(p,min(passes or k-2,k-2))
        info,mapping=run.metadata(dst)
        self.assertEqual(info["moves"],p*(k-1)-p*(p+1)//2)
        live=replay(self,clauses,dst)
        self.assertEqual(len(set(mapping.values())),len(mapping))
        # Reconstruct each permutation directly as a relabeling of indices.
        touched=0
        support=set()
        old={frozenset(c) for c in clauses}
        for i in range(1,p+1):
            for j in range(i+1,k):
                def move(x):
                    return j if x==i else i if x==j else x
                perm={}
                for u in range(k):
                    for v in range(k):
                        if u==v:
                            continue
                        x,y=a[u][v],a[move(u)][move(v)]
                        self.assertEqual(perm.setdefault(x,y),y)
                        self.assertEqual(perm.setdefault(-x,-y),-y)
                self.assertEqual({frozenset(perm.get(x,x) for x in c) for c in clauses},old)
                moved={abs(x) for x,y in perm.items() if x!=y}
                support.update(moved)
                touched+=sum(any(abs(x) in moved for x in c) for c in clauses)
        self.assertEqual(set(mapping),support)
        self.assertEqual(info["touched"],touched)
        f,steps,links=cost(k,decision["r"],len(moved),p,w,touched)
        self.assertEqual((info["variables"]-n,info["additions"]),(f,steps))
        self.assertEqual(len(live),len(clauses)+(0 if mode=="pairs-relabel" else links))
        return clauses,a,mapping,p,w,live

    def test_exact_projection(self):
        # Existentially eliminate the retained continuation variables by
        # enumerating them. Compare with every earlier star, including
        # comparisons no longer explicitly present in the rewritten CNF.
        for kind in ("undirected","tournament","directed","ramsey"):
            for k,p,w in [(4,1,1),(4,2,0),(4,2,2),(5,3,0)]:
                if k==5 and kind=="directed":
                    continue
                with self.subTest(kind=kind,k=k,p=p,w=w):
                    n,r=instance(k,kind)
                    rows,a,mapping,p,width,live=self.compile(n,r,passes=p,width=w)
                    inverse={mapping.get(i,i):i for i in range(1,n+1)}
                    for c in live:
                        for x in c:
                            inverse.setdefault(abs(x),len(inverse)+1)
                    self.assertLessEqual(len(inverse),16)
                    rewrite=[[inverse[abs(x)]*(1 if x>0 else -1) for x in c] for c in live]
                    actual={v[:n] for v in models(len(inverse),rewrite)}
                    target={v for v in models(n,rows) if ordered(a,v,p,width)}
                    self.assertTrue(target)
                    self.assertEqual(actual,target)

    def test_controls(self):
        for kind in ("undirected","tournament","directed","ramsey"):
            n,r=instance(6,kind)
            a=self.compile(n,r,seed=27,width=3)
            b=self.compile(n,r,seed=27,width=3,mode="pairs-relabel")
            self.assertEqual(a[:5],b[:5])
            # Retained order clauses and live input images are interleaved by ID.
            images={b[2].get(i,i) for i in range(1,n+1)}
            expected=[{b[2].get(abs(x),abs(x))*(1 if x>0 else -1) for x in c} for c in b[0]]
            self.assertCountEqual(b[-1],expected)
            self.assertTrue(all(abs(x) in images for c in b[-1] for x in c))
            retained=iter(a[-1])
            self.assertTrue(all(any(c==d for d in retained) for c in b[-1]))
            self.compile(n,r+[[1]],skip=True)
        n,r=instance(5,"undirected")
        self.compile(n,r[:-1],skip=True)
        self.compile(n,r+[[1,-1]],skip=True)
        self.compile(n,r+[[1,1]],skip=True)
        self.compile(n,r+[[1,-2]],skip=True)

    def test_join_and_models(self):
        if not BINARIES["cadical"].is_file():
            self.skipTest("build CaDiCaL first")
        for kind,k,status in (("ramsey",6,"UNSAT"),("ramsey",5,"SAT"),
                             ("tournament",6,"SAT"),("directed",5,"SAT")):
            n,r=instance(k,kind)
            self.src.write_bytes(encode(n,r,seed=9))
            for mode in ("pairs","pairs-relabel","adaptive"):
                result=run.solve(self.src,self.target(),mode,"cadical",screen_ms=3000)
                self.assertEqual((result["status"],result["stage"],result["action"]),
                                 (status,"applied","pairs"))
                self.assertEqual(result["certificate"],"LRAT" if status=="UNSAT" else "model")
