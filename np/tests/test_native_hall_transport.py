"""Signed shuffles, missing premises and both certificate formats."""
from itertools import combinations
from unittest import TestCase

from np.tests import test_native_frontend as base
from np.tests.test_native_frontend import encode


def sites(p, n):
    def x(i, j):
        return 1+i*n+j
    def guard(j):
        return 1+p*n+j
    def q(j, h):
        return 1+(p+1)*n+j*(p-1)+h
    rows = [[x(i,j) for j in range(n)] for i in range(p)]
    rows += [[-guard(j), *(q(j,h) for h in range(p-1))] for j in range(n)]
    rows += [[-x(i,j), guard(j)] for j in range(n) for i in range(p)]
    rows += [[-x(i,j), -x(v,j)] for j in range(n) for i,v in combinations(range(p),2)]
    rows += [[-guard(i), -guard(j), -q(i,h), -q(j,h)]
             for h in range(p-1) for i,j in combinations(range(n),2)]
    return 2*p*n, rows


def counter(groups, size, delta=0):
    # Interleave clique members in counter order. At most one false per group.
    n = groups*size
    limit = n-groups-1+delta
    def s(i,j):
        return n+1+i*limit+j
    rows = [[i,j] for i,j in combinations(range(1,n+1),2) if (j-i)%groups==0]
    rows += [[-s(0,j)] for j in range(1,limit)]
    for i in range(n-1):
        rows.append([-(i+1),s(i,0)])
        if i:
            rows += [[-s(i-1,j),s(i,j)] for j in range(limit)]
            rows += [[-(i+1),-s(i-1,j-1),s(i,j)] for j in range(1,limit)]
    rows += [[-(i+1),-s(i-1,limit-1)] for i in range(1,n)]
    return n+(n-1)*limit,rows


def short_rows():
    # Five rows, four columns. Two ALOs are binary. A stray cross edge joins
    # two columns. The resource AMOs include sequential counter auxiliaries.
    rows = [[1,2], [3,4], [5,6,7,8], [9,10,11,12], [13,14,15,16]]
    for i in range(4):
        a,b,c,d = [row[i] for row in [[1,2,3,4], *rows[2:5]]]
        u,v,w = range(17+3*i,20+3*i)
        rows += [[-a,u],[-b,v],[-u,v],[-b,-u],[-c,w],[-v,w],[-c,-v],[-d,-w]]
    return 60000, rows+[[-5,-10]]


class RecoveredHall(TestCase):
    checked = base.FrontTests.checked

    def test_sites(self):
        for p,n in ((4,4),(4,9),(5,5),(5,11),(8,12),(9,14)):
            vars_, rows = sites(p,n)
            c,b = p-1,(p-1).bit_length()
            hall = (11*c**3-6*c*c-2*c)//3
            expected = n*p*b+2*n*c*b+p*c*(1+b)+c*(p*(p-1)//2)+n*p*c+n*p+p+hall
            for seed in range(3):
                stats = self.checked(encode(vars_, rows, seed), 20)
                self.assertEqual(stats["path"], "activation-hall")
                self.assertEqual(int(stats["proof_steps"]), expected)
        self.checked(encode(*sites(5,9),seed=4),20,lrat=False)

    def test_each_premise_kind(self):
        p,n = 5,7
        nv,rows = sites(p,n)
        for i in (0,p,p+n,p+n+p*n,len(rows)-1):
            # Each deletion lets a demand, link, or exclusion go unused.
            self.checked(encode(nv,rows[:i]+rows[i+1:],seed=i),0)
        broken = rows[:-1]+[rows[-1][:-1]+[-rows[-1][-1]]]
        self.checked(encode(nv,broken,seed=8),0)

    def test_counter(self):
        for k,size in ((2,4),(3,5),(5,4)):
            for seed in range(4):
                stats = self.checked(encode(*counter(k,size),seed=seed),20)
                self.assertEqual(stats["path"],"omission-hall")
                self.assertEqual(int(stats["omission"]),k)
            # Selecting all but the first member per clique meets this bound.
            self.checked(encode(*counter(k,size,1),seed=2),0)
        self.checked(encode(*counter(3,4),seed=5),20,lrat=False)

    def test_counter_deletions(self):
        n,rows = counter(3,5)
        for i in (0, len(rows)-1, next(j for j,r in enumerate(rows)
                                        if len(r)==3 and r[0]==-3 and r[1]==-27)):
            self.checked(encode(n,rows[:i]+rows[i+1:],seed=i),0)

    def test_short_rows(self):
        n,rows = short_rows()
        result = self.checked(encode(n,rows),20)
        self.assertEqual(result["path"],"implied-component")
        self.checked(encode(n,rows[1:]),0)
