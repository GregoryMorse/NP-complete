"""Cross-check lifted SAT models, OR extension traces and partial palette proposals."""
from itertools import combinations, product
import unittest

from np.native_sat import route
from np.native_sat.rewrite import run
from np.tests import test_native_frontend as front
from np.tests import test_native_adaptive as adapt
from np.tests.test_native_rewrite import models


def substitute(rows):
    for clause in rows:
        branches = [[]]
        for lit in clause:
            a,b = 2*abs(lit)-1,2*abs(lit)
            if lit>0:
                branches = [c+[a,b] for c in branches]
            else:
                branches = [c+[-x] for c in branches for x in (a,b)]
        yield from branches


def trits(n, equations):
    choices = [[3*i+j+1 for j in range(3)] for i in range(n)]
    rows = choices+[[-x,-y] for c in choices for x,y in combinations(c,2)]
    for variables,coeffs,rhs in equations:
        for point in product(range(3),repeat=4):
            if sum(x*a for x,a in zip(point,coeffs,strict=True))%3!=rhs:
                rows.append([-choices[v][x] for v,x in zip(variables,point,strict=True)])
    return rows


@unittest.skipUnless(route.FRONT.exists(),"build the frontend first")
class LiftedModels(unittest.TestCase):
    checked = front.FrontTests.checked

    def test_signed_field3(self):
        for seed,coeffs in enumerate(product((1,2),repeat=3)):
            rows = trits(4,[(range(4),(1,*coeffs),seed%3)])
            self.assertEqual(len(list(models(12,rows))),27)
            st = self.checked(front.encode(12,rows,seed),10)
            self.assertEqual((st["path"],st["rank"]),("field3","1"))
        rows = trits(5,[(range(4),(2,1,1,1),2),(range(1,5),(2,1,2,1),1)])
        self.assertEqual(self.checked(front.encode(15,rows,35),10)["rank"],"2")
        self.checked(front.encode(15,rows[:-1]),0,args=("--no-hall",))
        self.checked(front.encode(15,rows),0,args=("--no-tables","--no-hall"))
        bad = trits(4,[(range(4),(1,1,1,1),0)])
        bad[-1] = [-1,-4,-7,-10]  # 54 forbidden points still, no affine plane.
        self.checked(front.encode(12,bad),0,args=("--no-hall",))

    def test_shortened(self):
        rows = [[1,2,3],[1,-2,-3],[-1,2,-3],[-1,-2]]
        self.assertEqual(len(list(models(3,rows))),3)
        for seed in range(4):
            st=self.checked(front.encode(3,rows,seed),10)
            self.assertEqual((st["path"],st["partial"]),("shortened","1"))
        # No model survives this extra restriction. A guessed parity
        # completion is never used to conclude UNSAT.
        self.checked(front.encode(3,rows+[[-1],[-2],[-3]]),0,args=("--no-hall",))

    def test_or_projection(self):
        n,source=front.complete_graph(3)
        self.assertFalse(any(models(n,source)))
        rows=list(substitute(source))
        self.assertFalse(any(models(2*n,rows)))
        for seed in range(5):
            for lrat in (True,False):
                st=self.checked(front.encode(2*n,rows,seed),20,lrat=lrat)
                self.assertEqual((st["path"],int(st["or_pairs"])),("or-parity",n))
                expected=3*n+sum((1<<q)-1+((1<<q) if q<3 else 0)
                                 for q in (sum(x<0 for x in c) for c in source))
                self.assertEqual(int(st["or_steps"]),expected)
        # One missing branch under a negative OR leaves a satisfiable
        # formula even when collapsing the remaining signs suggests UNSAT.
        for i in {next(i for i,c in enumerate(rows) if len(c)==w) for w in set(map(len,rows))}:
            damaged = rows[:i]+rows[i+1:]
            self.assertTrue(any(models(2*n,damaged)))
            self.checked(front.encode(2*n,damaged),0,args=("--no-affine","--no-hall"))
        self.checked(front.encode(2*n,rows),0,args=("--no-tables","--no-affine","--no-hall"))


@unittest.skipUnless(run.BINARY.exists(),"build the rewrite tool first")
class Recovery(unittest.TestCase):
    setUp = adapt.Adaptive.setUp
    target = adapt.Adaptive.target
    compile = adapt.Adaptive.compile

    def test_partial_and_multiple_owners(self):
        # The fourth colour has a distinguished role at every vertex.
        rows=adapt.palette(5,4)
        rows += [[-4*(i+1)] for i in range(5)]
        for seed in range(3):
            info,*_=self.compile(20,rows,seed=seed)
            self.assertEqual((info["slice"],info["k"],info["r"]),(1,3,5))
        # Duplicate ownership is harmless when the cells agree.
        rows=adapt.palette(5,3)
        info,*_=self.compile(15,rows+rows[:5],seed=17)
        self.assertEqual((info["slice"],info["k"],info["r"]),(1,3,5))

    def test_ae_routing(self):
        from np.benchmarks.blind25.build import binary
        if not binary("ae").exists():
            self.skipTest("build benchmark references first")
        self.src.write_bytes(front.encode(15,adapt.palette(5,3)))
        hit=run.solve(self.src,self.target(),"adaptive","ae",screen_ms=2000)
        self.assertEqual((hit["stage"],hit["backend"],hit["status"]),("applied","cadical","SAT"))
        self.src.write_bytes(front.encode(1,[[1]]))
        miss=run.solve(self.src,self.target(),"auto","ae")
        self.assertEqual((miss["backend"],miss["status"]),("ae","SAT"))
        self.src.write_bytes(front.encode(1,[[1],[-1]]))
        miss=run.solve(self.src,self.target(),"auto","ae")
        self.assertEqual((miss["backend"],miss["certificate"]),("ae","DRAT"))
