"""Reverse elimination of a matching of cells, with no row uniqueness axiom."""
from itertools import combinations
from pathlib import Path
import tempfile
import unittest

from np.benchmarks.atlas33.strict import check, clauses
from np.native_sat import route
from np.native_sat.build import WORK
from np.tests import test_native_frontend as front
from np.tests.test_native_rewrite import models


def eliminated(k, e):
    def x(i,j):
        return 1+i*k+j

    rows=[]
    for i in range(k+1):
        row=[x(i,j) for j in range(k) if not i==j<e]
        if i<e:
            rows.extend(row+[-x(r,i)] for r in range(k+1) if r!=i)
        else:
            rows.append(row)
    for j in range(k):
        rows.extend([-x(i,j),-x(r,j)] for i,r in combinations(range(k+1),2)
                    if j>=e or j not in (i,r))
    return k*(k+1),rows


@unittest.skipUnless(route.FRONT.exists(),"build the frontend first")
class Restore(unittest.TestCase):
    checked=front.FrontTests.checked

    def test_partial_and_full(self):
        for k in (3,5,12):
            for e in (1,(k+1)//2,k):
                n,rows=eliminated(k,e)
                for seed in (None,62,7):
                    with self.subTest(k=k,e=e,seed=seed):
                        stats=self.checked(front.encode(n,rows,seed),20)
                        self.assertEqual(stats["path"],"restored-hall")
                        self.assertEqual(int(stats["restored"]),e)
                        self.assertEqual(int(stats["proof_steps"]),
                                         (11*k**3-6*k**2-2*k)//3+e*(k+1))
        self.checked(front.encode(*eliminated(6,4),13),20,lrat=False)

    def test_missing_premises(self):
        n,rows=eliminated(3,3)
        self.assertFalse(any(models(n,rows)))
        for j in (0,3,9,len(rows)-1):
            # Keep the clause count, but remove a necessary premise.
            changed=rows.copy()
            changed[j]=rows[j-1]
            self.assertTrue(any(models(n,changed)))
            self.checked(front.encode(n,changed,4),0)
        self.checked(front.encode(n,rows),0,args=("--no-tables",))

    def test_strict_replay(self):
        n,rows=eliminated(8,5)
        with tempfile.TemporaryDirectory(dir=WORK) as tmp:
            src=Path(tmp)/"source.cnf"
            src.write_bytes(front.encode(n,rows,32))
            result=route.solve(src,Path(tmp)/"run",backend="none",front_ms=2000)
            self.assertEqual(result["status"],"UNSAT")
            with (Path(tmp)/"run/front/proof").open("rb") as f:
                counts=check(clauses(src,dict(n=n,m=len(rows))),len(rows),f)
            self.assertEqual(counts["retained"],len(rows))
            self.assertEqual(sum(counts[key] for key in ("rup","rat","pure")),1744+45)
