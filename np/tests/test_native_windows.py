"""Packing, conditional Hall and modular span regressions."""
from itertools import combinations
from math import gcd
from random import Random
import unittest

from np.native_sat import route
from np.tests import test_native_frontend as base
from np.tests.test_native_frontend import encode


def circle(n,d,clique,wrap=True):
    # n rows and n positions. The first 'clique' rows repel each other.
    def x(i,j):
        return 1+i*n+j
    var=n*n
    rows=[[x(i,j) for i in range(n)] for j in range(n)]
    groups=[]
    for i in range(n):
        roots=[]
        for start in range(0,n,d):
            root=x(i,start)
            for s in range(start+1,min(n,start+d)):
                var+=1
                rows.extend([[-var,root,x(i,s)],[-root,var],[-x(i,s),var]])
                root=var
            roots.append(root)
        rows.append(roots)
        groups.append(roots)
    for i,j in combinations(range(clique),2):
        rows.extend([-a,-b] for a,b in zip(groups[i],groups[j]))
        for a in range(n):
            for b in range(n):
                if abs(a-b)<d or (wrap and n-abs(a-b)<d):
                    rows.append([-x(i,a),-x(j,b)])
    return var,rows


def sparse(n,tree=False):
    # Sibling cliques give the leaves of a ternary tree degree three.
    # The other fixture is the second power of a cycle.
    edges=([e for i in range((n-1)//3)
            for e in combinations((i,3*i+1,3*i+2,3*i+3),2)] if tree else
           [(i,(i+step)%n) for i in range(n) for step in (1,2)])
    rows=[]
    for i in range(n):
        xs=[v for v,e in enumerate(edges,1) if i in e]
        rows.append(xs)
        rows.extend([-x,-y] for x,y in combinations(xs,2))
    return len(edges),rows


def hall(k):
    return (11*k**3-6*k*k-2*k)//3


def cover(n,d,cap):
    # Each choice hits d consecutive demands on a cycle of length n.
    # Two distinct literals have each possible starting point.
    rows=[[(2*((i-j)%n)+a) for j in range(d) for a in (1,2)] for i in range(n)]
    var=2*n
    prev=[]
    for x in range(1,2*n+1):
        if prev:
            rows.append([-x,-prev[-1]])
        if x==2*n:
            break
        state=list(range(var+1,var+cap+1))
        var+=cap
        rows.append([-x,state[0]])
        rows.extend([-s,t] for s,t in zip(prev,state))
        rows.extend([-x,-s,t] for s,t in zip(prev,state[1:]))
        prev=state
    return var,rows


def steps(k,h,b,g):
    # k compressed rows, b bins of g leaves, h consecutive bins/window.
    cells=k*b*(g+1)+k
    pairs=k*(k-1)//2*b*(2*h-1)*(g+1)
    windows=(k-1)*b*(h+1)+(k-1)*(k-2)//2*b*(h+1)
    return cells+pairs+windows+b*(k-1+hall(k-2))+1


@unittest.skipUnless(route.FRONT.is_file(),"build atlas-front first")
class WindowTests(unittest.TestCase):
    checked=base.FrontTests.checked

    def test_windows(self):
        for n,d in ((11,3),(10,3),(22,6),(19,4)):
            k=(n+d-1)//d
            g=gcd(n,d)
            v,rows=circle(n,d,k)
            for signed in (False,True):
                if signed:
                    flip=Random(81).sample(range(1,v+1),v//2)
                    rows=[[(-x if abs(x) in flip else x) for x in c] for c in rows]
                info=self.checked(encode(v,rows),20)
                self.assertEqual(info["path"],"window-hall")
                self.assertEqual(int(info["anchors"]),n//g)
                self.assertEqual(int(info["proof_steps"]),steps(k,d//g,n//g,g))
        self.checked(encode(*circle(11,3,4)),20,lrat=False)

    def test_direct(self):
        info=self.checked(encode(*circle(12,3,5)),20)
        self.assertEqual((info["path"],int(info["anchors"]),int(info["proof_steps"])),
                         ("window-hall",0,hall(4)))

    def test_possible(self):
        # Positions 0,d,2d,... are a witness on a line and at exact capacity.
        for n,d,k,wrap in [(12,3,4,True),(11,3,4,False),(11,3,3,True)]:
            v,rows=circle(n,d,k,wrap)
            self.checked(encode(v,rows),0)
            self.checked(encode(v,rows,seed=8),0)

    def test_guardrails(self):
        v,r=circle(11,3,4)
        self.checked(encode(v,r),0,args=("--no-tables",))
        self.checked(encode(v,r),0,args=("--no-hall",))
        # Deleting one of the circular separation clauses can break
        # the proof. A failed candidate must leave an empty stream.
        bad=[c for c in r if set(c)!={-1,-22}]
        self.assertLess(len(bad),len(r))
        self.checked(encode(v,bad),0)

    def test_modular(self):
        for n in (11,25,55):
            v,rows=sparse(n)
            for seed in (None,1,7):
                info=self.checked(encode(v,rows,seed=seed),20)
                self.assertEqual(info["path"],"modular")
        for n in (6,20):
            self.checked(encode(*sparse(n),seed=7),0)

    def test_sparse_tree(self):
        for n,after in [(13,1179),(121,24651),(253,55643)]:
            v,rows=sparse(n,True)
            # The original BFS visits this particular tree in index order.
            span=sum(b-a for i in range((n-1)//3)
                     for a,b in combinations((i,3*i+1,3*i+2,3*i+3),2))
            before=2*(3*n+1)+2*n+1+12*v+16*span
            info=self.checked(encode(v,rows),20)
            self.assertEqual(int(info["proof_steps"]),after)
            self.assertLess(after,before)

    def test_threshold(self):
        for u,d in [(2,2),(3,2),(3,3),(4,4),(7,2)]:
            v,rows=cover(u*d+1,d,u)
            for seed in (None,14,26):
                stats=self.checked(encode(v,rows,seed),20)
                self.assertEqual(stats["path"],"threshold")
                self.assertEqual(int(stats["capacity"]),u)
                self.assertEqual(int(stats["divisor"]),d)
                self.checked(encode(*cover(u*d,d,u),seed=seed),0)
                self.checked(encode(*cover(u*d+1,d,u+1),seed=seed),0)
                self.checked(encode(v,rows[:-1],seed),0)
        self.checked(encode(*cover(7,2,3)),20,lrat=False)

    def test_threshold_gaps(self):
        v,rows=cover(5,2,2)
        self.checked(encode(v,rows),0,args=("--no-tables",))
        self.checked(encode(v,rows),0,args=("--no-hall",))
        # Drop each demand, then drop essential counter links one by one.
        for i in (*range(5),5,8,len(rows)-1):
            self.checked(encode(v,rows[:i]+rows[i+1:]),0)
