"""Signed controls for local refinement, dense Hall proofs and lifted slots."""
import unittest
from np.tests import test_native_adaptive as adapt
from np.tests import test_native_frontend as front
from np.tests.test_native_rewrite import models
from itertools import combinations, product
import subprocess
from np.native_sat import route
from np.native_sat.rewrite import run
from np.tests.test_native_frontend import encode,table


def capacitated(caps,n):
    k=len(caps)
    r=[list(range(k*i+1,k*i+k+1)) for i in range(n)]
    return k*n,r+[[-r[i][j] for i in subset] for j,b in enumerate(caps)
                 for subset in combinations(range(n),b+1)]


def pair_action(n):
    edge={e:i+1 for i,e in enumerate(combinations(range(n),2))}
    rows=[[edge[a,b],edge[a,c],edge[b,c]] for a,b,c in combinations(range(n),3)]
    rows.extend([[-x for x in r] for r in rows])
    return len(edge),rows


def large_support():
    # Three roots, each with 256 uniquely tagged children.
    rows=[]
    for i in range(3):
        for j in range(256):
            v=4+256*i+j
            rows.append([-i-1,v])
            rows.extend([[-v,772+b] for b in range(8) if (j>>b)&1])
    for b in range(8):
        rows.extend([[-772-b,780+u] for u in range(b+1)])
    return 787,rows


def triangles(n):
    return 3*n,[[-i-x-1,i+1+(x+1)%3] for i in range(0,3*n,3) for x in range(3)]


def projected(n,k):
    idx=0
    def new():
        nonlocal idx
        idx+=1
        return idx
    edge={e:new() for e in combinations(range(n),2)}
    pick=[[new() for v in range(n)] for i in range(k+1)]
    paint=[[new() for h in range(k)] for v in range(n)]
    rows=pick+paint
    for a,b in combinations(pick,2):
        for v,w in product(range(n),repeat=2):
            c=[-a[v],-b[w]]
            if v!=w:
                c.append(edge[tuple(sorted([v,w]))])
            rows.append(c)
    for (v,w),g in edge.items():
        rows.extend([[-g,-x,-y] for x,y in zip(paint[v],paint[w])])
    return idx,rows


def rectangle(k):
    # Force the large-input dispatch without thousands of distinct literals.
    rows=[list(range(i*k+1,i*k+1+k)) for i in range(k+1)]
    mutex=[[-a[j],-b[j]] for a,b in combinations(rows,2) for j in range(k)]
    return k*(k+1),rows+mutex+[mutex[0]]*90001

@unittest.skipUnless(route.FRONT.is_file(),"build the frontend first")
class HallTests(unittest.TestCase):
    checked=front.FrontTests.checked

    def test_prefix_trace(self):
        for k in (3,4,7,10):
            n,rows=rectangle(k)
            data=encode(n,rows,seed=k)
            st=self.checked(data,20)
            self.assertEqual(st["path"],"clique-hall")
            self.assertEqual(int(st["clique"]),k+1)
            self.assertEqual(3*int(st["proof_steps"]),11*k**3-6*k*k-2*k)
            if k==3:
                self.checked(data,20,lrat=False)
                # Delete a *nonduplicated* exclusion. The formerly
                # conflicting pair can share a colour, giving a model.
                rows.pop(k+2)
                self.checked(encode(n,rows),0)
                self.assertTrue(any(models(n,rows[:k+1+k*k*(k+1)//2-1])))

    def test_alignment(self):
        n,rows=rectangle(4)
        # An inconsistent permutation along one edge of the cycle
        # satisfies the row-pair degree test but cannot form a rectangle.
        rows[9],rows[10]=[-1,-10],[-2,-9]
        self.checked(encode(n,rows,seed=13),0)

    def test_projection(self):
        for n,k in [(6,4),(7,4),(8,5)]:
            v,rows=projected(n,k)
            for seed in (None,1,7):
                st=self.checked(encode(v,rows,seed),20)
                self.assertEqual((st["path"],int(st["lifted"])),("colour-hall",n))
                self.assertEqual(int(st["hall"]),k+1)
        v,rows=projected(6,4)
        self.checked(encode(v,rows),20,lrat=False)
        self.checked(encode(v,rows[:-1],13),0)
        self.checked(encode(v,rows[1:]),0)

    def test_capacities(self):
        for caps in ((1,2),(2,2),(3,2),(1,2,3),(3,3,3)):
            n=sum(caps)
            for seed in (None,7):
                v,rows=capacitated(caps,n+1)
                st=self.checked(encode(v,rows,seed),20)
                self.assertEqual((st["path"],int(st["capacity"])),("capacity",max(caps)))
                self.assertEqual(int(st["hall"]),n+1)
                self.checked(encode(v,rows[:-1],seed),0)
                self.checked(encode(*capacitated(caps,n),seed),0)
            if len(caps)==2:
                self.assertFalse(any(models(v,rows)))
                self.assertTrue(any(models(v,rows[:-1])))
        self.checked(encode(*capacitated([1,2],4)),20,lrat=False)

    def test_complete_xor(self):
        a=table([1,2,3],lambda v:sum(v)%2)
        b=table([2,4,5],lambda v:sum(v)%2==0)
        for seed in range(3):
            st=self.checked(encode(40,a+b,seed),10)
            self.assertEqual((st["path"],int(st["rank"])),("xor",2))
        self.assertEqual(len(list(models(5,a+b))),8)
        self.assertEqual(self.checked(encode(5,a+b[:-1]),10)["path"],"shortened")
        self.checked(encode(5,a+b),0,args=("--no-tables",))


@unittest.skipUnless(run.BINARY.is_file(),"build the rewrite tool first")
class LocalRefinement(unittest.TestCase):
    setUp=adapt.Adaptive.setUp
    target=adapt.Adaptive.target
    compile=adapt.Adaptive.compile

    def test_edges(self):
        d,*_=self.compile(*pair_action(6))
        self.assertEqual((d["k"],d["r"],d["slice"]),(3,4,0))
        self.assertGreater(d["ir_nodes"],0)

    def test_large_classes_and_support(self):
        for (n,rows),width in [(triangles(43),3),(large_support(),257)]:
            self.src.write_bytes(encode(n,rows))
            target=self.target()
            subprocess.run([run.BINARY,"adaptive","lrat",self.src,target,"0","0"],check=True)
            data=dict(zip(run.DECISION,map(int,(target/"ready").read_text().split()),strict=True))
            self.assertEqual(data["r"],width)
            self.assertGreaterEqual(data["k"],3)
            nodes,visits,_,blocks=map(int,(target/"ir").read_text().split())
            self.assertEqual(nodes,data["ir_nodes"])
            self.assertEqual(blocks,data["k"])
            self.assertLess(visits,nodes*12*len(rows))
            if route.BINARIES["cadical"].exists():
                result=run.solve(self.src,self.target(),"adaptive","cadical",screen_ms=1000,emit_ms=3000)
                self.assertEqual((result["stage"],result["status"]),("applied","SAT"))
