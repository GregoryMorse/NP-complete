"""Direct and shuffled certificates for modular totals and counting lifts."""
from itertools import combinations
import unittest

from np.native_sat import route
from np.tests import test_native_frontend as base
from np.tests.test_native_frontend import encode, table
from np.tests.test_native_hall11 import projected


def count(n,q):
    blocks=list(combinations(range(n),q))
    rows=[]
    for i in range(n):
        xs=[j+1 for j,e in enumerate(blocks) if i in e]
        rows.append(xs)
        rows.extend([-x,-y] for x,y in combinations(xs,2))
    return len(blocks),rows


def bundles(k,width,n):
    size=k*width
    groups=[list(range(i*size+1,(i+1)*size+1)) for i in range(n)]
    return n*size,groups+[
        [-x,-y] for a,b in combinations(groups,2)
        for i,x in enumerate(a) for j,y in enumerate(b) if i//width==j//width]


def counters(n,caps,kind):
    """One unit of demand per row, resource columns bounded by counters."""
    m=len(caps)
    var=n*m
    def fresh():
        nonlocal var
        var+=1
        return var
    rows=[list(range(i*m+1,(i+1)*m+1)) for i in range(n)]
    def total(xs):
        if len(xs)==1:
            return xs
        a,b=total(xs[:len(xs)//2]),total(xs[len(xs)//2:])
        dst=[fresh() for _ in xs]
        for i in range(len(a)+1):
            for j in range(len(b)+1):
                if i+j:
                    rows.append(([-a[i-1]] if i else [])+([-b[j-1]] if j else [])+[dst[i+j-1]])
        return dst
    for j,k in enumerate(caps):
        xs=[r[j] for r in rows[:n]]
        if kind=="totalizer":
            rows.append([-total(xs)[k]])
        else:
            prev=[]
            for i,x in enumerate(xs):
                if i:
                    rows.append([-x,-prev[-1]])
                if i==n-1:
                    break
                state=[fresh() for _ in range(k)]
                rows.append([-x,state[0]])
                if not i:
                    rows.extend([-l] for l in state[1:])
                else:
                    rows.extend([-a,b] for a,b in zip(prev,state))
                    rows.extend([-x,-a,b] for a,b in zip(prev,state[1:]))
                prev=state
    return var,rows


@unittest.skipUnless(route.FRONT.is_file(),"build atlas-front first")
class Counting(unittest.TestCase):
    checked=base.FrontTests.checked

    def test_sweep(self):
        for n,q in ((5,2),(7,2),(5,3),(7,3),(5,4),(6,4),(7,5)):
            v,rows=count(n,q)
            for seed in (None,1,7):
                st=self.checked(encode(v,rows,seed),20)
                self.assertEqual(st["path"],"modular")
                self.assertEqual(int(st["modulus"]),q if n%2==0 or q%2 else 2)
                self.assertEqual(int(st["groups"]),n)
            if n==5:
                self.checked(encode(v,rows,17),20,lrat=False)

    def test_incomplete_or_divisible(self):
        for n,q in ((4,2),(6,2),(6,3)):
            # Full partitions exist in each of these formulas.
            self.checked(encode(*count(n,q),seed=3),0)
        n,rows=count(5,2)
        for omit in (0,1):
            # Remove one ALO or one edge conflict. A matching of the
            # other four vertices or a two-edge star now suffices.
            self.checked(encode(n,rows[:omit]+rows[omit+1:],seed=3),0)
        self.checked(encode(n,rows),0,args=("--no-tables",))

    def test_projection(self):
        st=self.checked(encode(*projected(25,7),seed=3),20)
        self.assertEqual((st['path'],int(st['proof_steps'])),('colour-hall',134615))

    def test_bundles(self):
        for k,b in ((3,2),(4,3)):
            n,rows=bundles(k,b,k+1)
            for seed in (None,2):
                st=self.checked(encode(n,rows,seed),20)
                self.assertEqual((st['path'],int(st['twins'])),('twin-hall',k))
                self.checked(encode(n,rows[:-1],seed),0)
                self.checked(encode(*bundles(k,b,k),seed),0)
        self.checked(encode(*bundles(4,2,5)),20,lrat=False)

    def test_semantic_counters(self):
        for kind in ("sinz","totalizer"):
            for caps in ([2,2],[1,2,2],[1,2,3,1]):
                for seed in (None,7):
                    n,rows=counters(sum(caps)+1,caps,kind)
                    st=self.checked(encode(n,rows,seed),20)
                    self.assertEqual(st['path'],'counter-hall',(kind,caps))
                    self.assertEqual(int(st["capacity"]),max(caps))
                    self.checked(encode(*counters(sum(caps),caps,kind),seed),0)
                    self.checked(encode(n,rows[:-1],seed),0)
            self.checked(encode(*counters(5,[2,2],kind)),20,lrat=False)

    def test_xor_units(self):
        eq=table([1,2,3],lambda v:sum(v)%2)
        for seed in (None,4):
            st=self.checked(encode(3,eq+[[1],[-2]],seed),10)
            self.assertEqual(int(st['rank']),3)
            self.checked(encode(3,eq+[[1],[-1]],seed),20)

    def test_auto_parity_dependency(self):
        # A third incidence on variable 1 hides the dependency from
        # the ordinary degree-two component check.
        xor=lambda a,b,c: table([a,b,c],lambda v:sum(v)%2)
        rows=xor(1,2,3)+xor(1,4,5)+[[1],[2],[3]]
        for seed in (None,7):
            data=encode(5,rows,seed)
            self.assertGreater(int(self.checked(data,20)["core_rows"]),0)
            self.checked(data,20,lrat=False)
            self.checked(data,0,args=("--no-tables",))
            self.checked(encode(5,rows+[[4,5]],seed),0)
            self.checked(encode(5,rows[:-1]+[[-3]],seed),10)
