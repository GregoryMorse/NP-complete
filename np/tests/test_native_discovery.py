"""Certified matching recovery, Tutte cuts and adversarial controls."""
from itertools import combinations
from pathlib import Path
import subprocess
import tempfile
import unittest

from np.tests import test_native_frontend as base
from np.native_sat import route


def graph(n,edges,*,sequential=False,alias=False,guard=False):
    """Edge variable on each endpoint. Orientation is local to this fixture."""
    incident=[[] for _ in range(n)]
    clauses=[]
    last=len(edges)
    for x,(u,v) in enumerate(edges,1):
        incident[u].append(x)
        if alias:
            last+=1
            clauses.extend([[-x,-last],[x,last]])
            x=-last
        incident[v].append(x)
    for stripe in incident:
        clauses.append(stripe)
        if sequential and len(stripe)>2:
            prev=None
            for i,x in enumerate(stripe):
                if prev:
                    clauses.append([-x,-prev])
                if i+1<len(stripe):
                    last+=1
                    clauses.append([-x,last])
                    if prev:
                        clauses.append([-prev,last])
                    prev=last
        else:
            clauses.extend([[-x,-y] for x,y in combinations(stripe,2)])
    if guard:
        clauses=[[last+1],[-last-1,last+2]]+[c+[-last-2] for c in clauses]
        last+=2
    return last,clauses


def bipartite(n,k):
    return n+k,[(u,n+v) for u in range(n) for v in range(k)]


def lobes(k,parts,size=3,*,thin=False,sparse=False):
    """Delete the first k vertices to separate complete odd components."""
    edges=[]
    for i in range(parts):
        start=k+i*size
        vs=range(start,start+size)
        edges.extend(combinations(vs,2))
        for j in range(k):
            if not sparse or j<=i<=j+2:
                edges.extend((j,v) for v in (vs[:1] if thin else vs))
    return k+size*parts,edges


def feasible(n,edges):
    adj=[0]*n
    for i,j in edges:
        adj[i]|=1<<j
        adj[j]|=1<<i
    def match(mask):
        if not mask:
            return True
        first=mask & -mask
        rest=mask^first
        choices=rest & adj[first.bit_length()-1]
        while choices:
            second=choices & -choices
            if match(rest^second):
                return True
            choices^=second
        return False
    return match((1<<n)-1)


@unittest.skipUnless(route.FRONT.exists(),"build the frontend first")
class DiscoveryTests(unittest.TestCase):
    checked=base.FrontTests.checked
    flags=("--no-graph","--no-affine")

    def test_signed_paths(self):
        for i in range(6):
            data=base.encode(*graph(*bipartite(5,4),sequential=True),seed=i)
            st=self.checked(data,20,args=self.flags,lrat=i%2==0)
            self.assertEqual(st["path"],"implied-hall")
            self.assertEqual(tuple(int(st[x]) for x in ("implied","longest","groups","columns")),
                             (40,5,5,4))
        self.checked(data,0,args=self.flags+("--no-discovery",))
        self.checked(data,0,args=self.flags+("--no-hall",))

    def test_conditional_signed_equivalences(self):
        for alias,guard in [(True,False),(False,True),(True,True)]:
            for i in range(3):
                data=base.encode(*graph(*bipartite(5,4),sequential=True,alias=alias,guard=guard),seed=i)
                st=self.checked(data,20,args=self.flags)
                self.assertEqual(st["path"],"implied-hall")
                self.assertEqual(int(st["aliases"]),20*alias)
                self.assertEqual(int(st["normalized"]),2*guard)
                self.assertGreater(int(st["closure"]),int(st["implied"]))
        # Releasing the guard makes every original choice optional.
        n,c=graph(*bipartite(5,4),sequential=True,alias=True,guard=True)
        self.checked(base.encode(n,c[1:]),0,args=self.flags)

    def test_balanced_and_missing_link(self):
        for alias in (False,True):
            self.checked(base.encode(*graph(*bipartite(5,5),alias=alias,sequential=True)),0,args=self.flags)
        n,c=graph(*bipartite(5,4),sequential=True)
        # One missing implication permits two active edges in a slot.
        c.remove([-5,-36])
        self.checked(base.encode(n,c),0,args=self.flags)

    def test_modular_hyperedges(self):
        # Five exact-one demands, each selectable triple serves three.
        n=5
        triples=list(combinations(range(n),3))
        rows=[]
        last=len(triples)
        for v in range(n):
            xs=[i+1 for i,e in enumerate(triples) if v in e]
            rows.append(xs)
            prev=None
            for i,x in enumerate(xs):
                if prev:
                    rows.append([-x,-prev])
                if i+1<len(xs):
                    last+=1
                    rows.append([-x,last])
                    if prev:
                        rows.append([-prev,last])
                    prev=last
        for seed in range(3):
            st=self.checked(base.encode(last,rows,seed),20,args=self.flags,lrat=seed!=1)
            self.assertEqual((st["path"],st["modulus"]),("implied-modular","3"))
            self.assertEqual(int(st["implied"]),45)

    def test_barriers(self):
        for k,r,thin,sparse in [(1,3,False,False),(2,3,False,False),
                                (1,3,True,False),(3,5,False,True)]:
            n,edges=lobes(k,k+2,r,thin=thin,sparse=sparse)
            self.assertEqual(n%2,0)
            for i in range(4):
                data=base.encode(*graph(n,edges,sequential=i>=2),seed=i)
                st=self.checked(data,20,args=self.flags,lrat=i%2==0)
                self.assertEqual(st["path"],"tutte")
                self.assertEqual(int(st["barrier"]),k)
                self.assertEqual(int(st["odd"]),k+1)
                # A complete lobe has the same total edge span in any
                # traversal order. The closure cost depends on the AMOs.
                span=r*(r*r-1)//6
                parity=(k+1)*(8*r+3+16*span+12*(r*(r-1)//2))
                self.assertEqual(int(st["parity_steps"]),parity)
                if not sparse:
                    width=k*(1 if thin else r)
                    weighted=width*(k+1)*(k+2)//2
                    grouping=(k+1)**2 + weighted + k*k*(k+1)//2
                    hall=(11*k**3-6*k*k-2*k)//3
                    self.assertEqual(int(st["proof_steps"]),
                                     int(st["closure"])+parity+grouping+hall)

    def test_odd_component_no_cut(self):
        n,edges=lobes(0,1,5)
        st=self.checked(base.encode(*graph(n,edges,sequential=True)),20,args=self.flags)
        self.assertEqual((st["path"],st["barrier"],st["odd"]),("tutte","0","1"))

    def test_perfect_and_near_perfect(self):
        for k in (1,2,3):
            n,e=lobes(k,k)
            self.assertTrue(feasible(n,e))
            self.checked(base.encode(*graph(n,e,sequential=True)),0,args=self.flags)
        # Adding one edge between two odd lobes repairs the obstruction.
        n,e=lobes(1,3)
        e.append((1,4))
        self.assertTrue(feasible(n,e))
        self.checked(base.encode(*graph(n,e)),0,args=self.flags)

    def test_damaged_trace(self):
        with tempfile.TemporaryDirectory(dir=route.WORK) as d:
            src,proof=Path(d)/"case.cnf",Path(d)/"new.lrat"
            src.write_bytes(base.encode(*graph(*lobes(2,4),sequential=True)))
            p=subprocess.run([route.FRONT,"--lrat",src,proof],timeout=10,capture_output=True)
            self.assertEqual(p.returncode,20,p.stderr)
            base.verify_lrat(src,proof,timeout=10)
            lines=proof.read_bytes().splitlines()
            lines[-1]=lines[-1].split()[0]+b" 0 1 0"
            proof.write_bytes(b"\n".join(lines)+b"\n")
            with self.assertRaises((ValueError,RuntimeError)):
                base.verify_lrat(src,proof,timeout=10)
