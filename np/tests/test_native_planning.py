"""Reversible raw-bit actions and one-way reset words, with model replay."""
from itertools import combinations
from random import Random
import unittest

from np.tests import test_native_frontend as base
from np.native_sat import route


def shuffle(n,rows,seed):
    rng = Random(seed)
    perm = list(range(1,n+1))
    rng.shuffle(perm)
    rows = [[perm[abs(x)-1]*(1 if x>0 else -1) for x in row] for row in rows]
    rng.shuffle(rows)
    for row in rows:
        rng.shuffle(row)
    return base.encode(n,rows)


def automaton(n,t):
    # The two choices are a rotation and a single coalescence.
    rows = []
    for i in range(t):
        a,b = n*t+2*i+1,n*t+2*i+2
        rows.append([a,b])
        for x in range(n):
            for g,y in [(a,(x+1)%n),(b,x or 1)]:
                rows.append([-g,i*n+y+1]+([-((i-1)*n+x+1)] if i else []))
    rows.extend([-x,-y] for x,y in combinations(range((t-1)*n+1,t*n+1),2))
    return (n+2)*t,rows


def transport(t,*,gates=False,cut=False,bad=False):
    # All actions rotate the same four wires. Which two get flipped is
    # a function of the selected action. Parity is always preserved.
    n=4*(t+1)
    rows=[[1],[-2],[-3],[-4]]
    solution=[True,False,False,False]
    for i in range(t):
        guards=[n+j for j in range(1,5)]
        n+=4
        if gates:
            n+=2
            for k,g in enumerate(guards):
                x=n if k&1 else -n
                y=n-1 if k&2 else 1-n
                rows.extend([[-g,x],[-g,y],[g,-x,-y]])
        else:
            rows.append(guards)
            rows.extend([-x,-y] for x,y in combinations(guards,2))
        for k,g in enumerate(guards):
            for j in range(4):
                flip=j==k or j==(k+1)%4
                x=4*i+j+1
                y=(4*(i+1)+(j+1)%4+1)*(-1 if flip else 1)
                if gates:
                    n+=1
                    rows.append([-g,n])
                    g0=n
                    rows.extend([[g0,x,y],[g0,-x,-y]])
                else:
                    g0=g
                rows.extend([[-g0,-x,y],[-g0,x,-y]])
        solution=[solution[-1],not solution[0],not solution[1],solution[2]]
        if (cut and i+1==t//2) or i+1==t:
            if bad and i+1==t:
                solution[0]=not solution[0]
            rows.extend([(4*(i+1)+j+1)*(1 if x else -1)] for j,x in enumerate(solution))
    return n,rows


@unittest.skipUnless(route.FRONT.exists(),"build atlas-front")
class PlanningTests(unittest.TestCase):
    checked=base.FrontTests.checked

    def test_reset(self):
        for n in (3,5,10):
            t=(n-1)**2
            data=shuffle(*automaton(n,t),seed=n)
            stats=self.checked(data,10)
            self.assertEqual(stats["path"],"synchronization")
            self.assertEqual(int(stats["horizon"]),t)
            self.assertEqual(int(stats["wires"]),n)

    def test_misses_are_not_refutations(self):
        flags=("--no-affine","--no-hall")
        short=shuffle(*automaton(6,24),seed=22)
        self.checked(short,0,args=flags)
        for gates in (False,True):
            self.checked(shuffle(*transport(11,gates=gates,bad=True),seed=4),0,args=flags)
        data=shuffle(*automaton(6,25),seed=9)
        self.checked(data,0,args=(*flags,"--no-planning"))
        n,rows=transport(6)
        del rows[next(i for i,c in enumerate(rows) if len(c)==3)]
        self.checked(shuffle(n,rows,seed=10),0,args=flags)

    def test_disjoint_separators(self):
        for gates in (False,True):
            for t in (2,5,6):
                data=shuffle(*transport(t,gates=gates,bad=True),seed=t)
                for lrat in (True,False):
                    stats=self.checked(data,20,lrat=lrat)
                    self.assertEqual(stats["path"],"separator")
                    self.assertGreater(int(stats["separators"]),0)
                    self.assertGreater(int(stats["proof_steps"]),int(stats["separators"]))

    def test_signed_transfers(self):
        for t in (2,7,31,32,40):
            for gates in (False,True):
                data=shuffle(*transport(t,gates=gates,cut=t>32),seed=t)
                stats=self.checked(data,10)
                self.assertEqual(stats["path"],"planning")
                self.assertEqual(int(stats["horizon"]),t)
                self.assertEqual(int(stats["wires"]),4)
                self.assertLessEqual(int(stats["forward_states"]),8)

    def test_over_budget(self):
        self.checked(shuffle(*transport(33),seed=42),0,args=("--no-affine","--no-hall"))


if __name__=="__main__":
    unittest.main()
