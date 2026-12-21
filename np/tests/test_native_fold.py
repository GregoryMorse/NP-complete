"""d-fold and conditional slots for exact counts and forward counters."""
from itertools import combinations
from unittest import TestCase

from np.benchmarks.atlas36.audit import machine
from np.benchmarks.atlas40.generate import graph
from np.tests import test_native_prefix as prefix
from np.tests import test_native_frontend as base
from np.tests.test_native_hall_transport import counter


def sinz(n,k,edges,triangular,dual):
    # Reuse the counter builder with n inputs and limit n-k.
    size,rows=counter(n,1,n+1-k,triangular=triangular,dual=dual)
    sign=-1 if dual else 1
    return size,rows+[[sign*(a+1),sign*(b+1)] for a,b in edges]


class FoldTests(TestCase):
    run_case=prefix.PrefixTests.run_case
    checked=base.FrontTests.checked

    def test_line(self):
        for rep in (2,3):
            _,n,edges=graph("line",rep)
            k=rep+4
            rows=list(machine(n,k))+[(-a-1,-b-1) for a,b in edges]
            for seed in (None,192):
                status,s=self.run_case(n,k,rows,seed)
                self.assertEqual((status,s["path"],int(s["rank_fold"])),(20,"fold-hall",2))
                self.assertEqual((int(s["columns"]),int(s["rank_roles"])),(2*k-1,2*n))
            # Removing the common endpoint exclusion for {0,1},{0,2}
            # permits both edges and a perfect matching of the remaining vertices.
            rows.remove((-1,-2))
            pairs=list(combinations(range(2*k-1),2))
            chosen=[1,2]+[1+pairs.index((i,i+1)) for i in range(3,2*k-1,2)]
            self.assertTrue(prefix.accepts(rows,n,k,chosen))
            self.assertNotEqual(self.run_case(n,k,rows,193)[0],20)

    def test_branch_and_fold(self):
        _,n,edges=graph("line",2)
        edges.extend((n+i,n+(i+1)%5) for i in range(5))
        n+=5
        rows=list(machine(n,8))+[(-a-1,-b-1) for a,b in edges]
        status,s=self.run_case(n,8,rows,190)
        self.assertEqual((status,s["path"],int(s["columns"])),(20,"fold-hall",15))
        self.assertGreater(int(s["join_steps"]),0)

    def test_odd_cycles(self):
        for n in (5,7,13):
            k=(n+1)//2
            rows=list(machine(n,k))+[(-i,-(i%n+1)) for i in range(1,n+1)]
            status,s=self.run_case(n,k,rows,193)
            self.assertEqual((status,s["path"],int(s["columns"])),(20,"fold-hall",n))
            # The diagonal has no (k,0) mutexes. Its disabling unit is essential.
            zero=n+1+sum(i+1 for i in range(1,k))
            rows.remove((-zero,))
            self.assertNotEqual(self.run_case(n,k,rows,194)[1]["path"],"fold-hall")

    def test_higher_folds(self):
        # Powers of cycles. Every 24 consecutive vertices form a clique.
        # The maximum independent set has size floor(n/24).
        for n,d,h in ((136,3,17),(138,4,23)):
            edges=[(-i-1,-((i+j)%n)-1) for i in range(n) for j in range(1,24)]
            rows=list(machine(n,6))+edges
            status,s=self.run_case(n,6,rows,192)
            self.assertEqual((status,s["path"],int(s["rank_fold"]),int(s["columns"])),
                             (20,"fold-hall",d,h))

    def test_sinz(self):
        for family,rep,k,path in (("line",2,6,"fold-hall"),("wheels",0,15,"branch-hall")):
            _,n,edges=graph(family,rep)
            for tri,dual in ((False,False),(True,True)):
                data=base.encode(*sinz(n,k,edges,tri,dual),seed=192)
                s=self.checked(data,20)
                self.assertEqual(s["path"],path)
                self.checked(data,20,lrat=False)
                self.checked(base.encode(*sinz(n,k-1,edges,tri,dual),seed=193),0)

    def test_sparse_omissions(self):
        edges=[(i,(i+1)%7) for i in range(7)]
        # A cycle with no high-degree anchors. Also put an isolate
        # inside the chain, where only its increments reveal it.
        for n,k,arcs in ((7,4,edges),(8,5,[(a+(a>=3),b+(b>=3)) for a,b in edges])):
            for seed in (191,192):
                data=base.encode(*sinz(n,k,arcs,True,True),seed)
                self.checked(data,20)
                self.checked(base.encode(*sinz(n,k-1,arcs,True,True),seed),0)
