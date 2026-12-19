"""Implication-path recovery on three independent choice consumers."""
from itertools import combinations
import unittest

from np.tests import test_native_frontend as base
from np.tests.test_native_domains import triangles
from np.native_sat import route


def encoded(n,clauses,groups,mode):
    rows=list(clauses)
    for i,group in enumerate(groups):
        style=mode if mode!="mixed" else ("sequential","path","direct")[i%3]
        if style=="sequential":
            previous=None
            for j,x in enumerate(group):
                if previous:
                    rows.append([-x,-previous])
                if j+1<len(group):
                    n+=1
                    rows.append([-x,n])
                    if previous:
                        rows.append([-previous,n])
                    previous=n
        else:
            for x,y in combinations(group,2):
                if style=="direct":
                    rows.append([-x,-y])
                else:
                    n+=2
                    rows.extend([[-x,n-1],[-(n-1),n],[-n,-y]])
    return n,rows


def assignment(domains,mode="sequential"):
    by_slot={}
    rows=[]
    n=0
    for slots in domains:
        stripe=[]
        for j in slots:
            n+=1
            by_slot.setdefault(j,[]).append(n)
            stripe.append(n)
        rows.append(stripe)
    return encoded(n,rows,by_slot.values(),mode)


def planes(p,bad,mode):
    n,c=triangles(p,bad)
    return encoded(n,c[:5]+[r for r in c[5:] if len(r)>2],c[:5],mode)


@unittest.skipUnless(route.FRONT.exists(),"build the frontend first")
class ProjectionTests(unittest.TestCase):
    checked=base.FrontTests.checked
    flags=("--no-graph","--no-affine")

    def test_components(self):
        for i,mode in enumerate(("sequential","mixed","path")):
            data=base.encode(*assignment([[0],*[range(4)]*4],mode),seed=22+i)
            st=self.checked(data,20,args=self.flags,lrat=i!=2)
            self.assertEqual(st["path"],"implied-component")
            self.assertEqual(int(st["columns"]),4)
            self.assertGreater(int(st["implied"]),0)
            self.checked(data,0,args=self.flags+("--no-discovery",))

    def test_clique(self):
        # A fifth vertex has no incident edges. Three palette slots,
        # four mutually conflicting vertices. Extra clauses break a
        # whole-formula partition, leaving the width-three bucket usable.
        for seed in range(5):
            n,c=assignment([range(3)]*4+[range(3,6)],"mixed")
            data=base.encode(n,c+[[1,4,7,10]],seed)
            st=self.checked(data,20,args=self.flags,lrat=seed!=0)
            self.assertEqual((st["path"],st["clique"]),("implied-clique","4"))
            self.assertEqual(int(st["implied"]),12)
            self.checked(data,0,args=self.flags+("--no-discovery",))

    def test_no_false_deficit(self):
        for seed in range(4):
            self.checked(base.encode(*assignment([range(4)]*4),seed),0,args=self.flags)
            n,c=assignment([range(3)]*4)
            c.remove([-4,-13])
            self.checked(base.encode(n,c,seed),0,args=self.flags)

    def test_prime_models_and_proofs(self):
        for p in (2,3,5,7,11):
            for bad in (False,True):
                for seed,mode in enumerate(("sequential","mixed","path")):
                    with self.subTest(p=p,bad=bad,mode=mode):
                        n,c=planes(p,bad,mode)
                        data=base.encode(n,c,seed=12+seed)
                        st=self.checked(data,20 if bad else 10,args=("--no-hall","--no-graph"),lrat=mode!="mixed")
                        self.assertEqual((st["path"],int(st["field"])),("implied-field",p))
                        self.assertGreater(int(st["recovered"]),0)
                        self.assertEqual(int(st["auxiliary"]),n-5*p)
                        if bad:
                            self.assertEqual(int(st["closure"]),0)
                        if mode=="sequential":
                            self.checked(data,0,args=("--no-hall","--no-graph","--no-discovery"))

    def test_primary_intermediate(self):
        n,c=triangles(3,True)
        c.remove([-1,-2])
        # Digit 4 belongs to a different EO row. The original conflict
        # follows from 1 -> 4 -> -2 with no binary-only variables.
        for seed in range(3):
            data=base.encode(n,c+[[-1,4],[-4,-2]],seed)
            args=("--no-hall","--no-graph")
            st=self.checked(data,20,args=args)
            self.assertEqual((st["path"],st["recovered"],st["auxiliary"]),
                             ("implied-field","1","0"))
            self.checked(data,0,args=args+("--no-discovery",))

    def test_unextendible_auxiliaries(self):
        n,c=planes(3,False,"sequential")
        # No model may be reported for a contradictory auxiliary fragment.
        c.extend([[n+1],[n+2],[-n-1,-n-2]])
        self.checked(base.encode(n+2,c,seed=15),0,args=("--no-hall","--no-graph"))
