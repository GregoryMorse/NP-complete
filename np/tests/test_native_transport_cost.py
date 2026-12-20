"""Independent witnesses for bounded window completion and token search."""
from itertools import product
from random import Random
import unittest

from np.native_sat import route
from np.tests import test_native_frontend as base


def windows(k, seed):
    # k separate windows, with 8 possible projections each. A forced
    # OR-tree output requires some matching projection at each position.
    n=4*k
    rows=[]
    for i in range(k):
        prev=None
        for sign in list(product((-1,1), repeat=4))[:8]:
            n+=1
            g=n
            for j,b in enumerate(sign):
                rows.append([-g,b*(4*i+j+1)])
            if prev is None:
                prev=g
            else:
                n+=1
                rows.append([-n,prev,g])
                prev=n
        rows.append([prev])
    rng=Random(seed)
    for c in rows:
        rng.shuffle(c)
    rng.shuffle(rows)
    return n,rows


def shifts(t,broken=False):
    # A different transition system from the retired inputs. Two three-bit
    # controls and eight distinct three-bit tokens. Moving the origin shifts
    # every token except the one entering the old origin.
    size=3
    cells=list(product(range(size), repeat=2))[1:]
    width=6+3*len(cells)
    n=(t+1)*width
    bits=[1,0,0,1,0,0]+[(j>>lane)&1 for j in range(8) for lane in range(3)]
    def pins(offset):
        return [[(offset+i+1)*(1 if v else -1)] for i,v in enumerate(bits)]
    rows=pins(0)
    previous=-1
    for step in range(t):
        controls=(n+1,n+2)
        n+=2
        chosen=-1
        for a in range(4):
            axis=a//2
            direction=1 if a%2==0 else -1
            dx,dy=(direction,0) if not axis else (0,direction)
            stop=3*axis+(2 if direction>0 else 0)
            n+=1
            g=n
            u,v=[x if a&(1<<i) else -x for i,x in enumerate(controls)]
            rows.extend([[-g,u],[-g,v],[g,-u,-v],[-g,-(step*width+stop+1)]])
            perm=[3*(i//3)+(i+(direction if i//3==axis else 0))%3 for i in range(6)]
            for x,y in cells:
                dest=((x-dx)%3,(y-dy)%3)
                if dest==(0,0):
                    dest=((-dx)%3,(-dy)%3)
                j=cells.index(dest)
                perm.extend([6+3*j+i for i in range(3)])
            for j,k in enumerate(perm):
                n+=1
                x,y=step*width+j+1,(step+1)*width+k+1
                rows.extend([[-g,n],[-n,x,-y],[-n,-x,y]])
            if chosen<0 and not bits[stop] and previous!=(a^1):
                chosen=a
                next_bits=[0]*width
                for j,k in enumerate(perm):
                    next_bits[k]=bits[j]
        assert chosen>=0
        previous,bits=chosen,next_bits
    if broken:
        bits[6]^=1
    return n,rows+pins(t*width)


@unittest.skipUnless(route.FRONT.exists(),"build atlas-front")
class ModelTests(unittest.TestCase):
    checked=base.FrontTests.checked

    def test_optional_choices(self):
        for k in (3,5,8):
            for seed in range(3):
                n,rows=windows(k,seed)
                stats=self.checked(base.encode(n,rows),10)
                self.assertEqual(stats["path"],"window-model")
                self.assertEqual(int(stats["distinct"]),k)

    def test_long_shift(self):
        for t in (29,32,33,36,64):
            data=base.encode(*shifts(t))
            stats=self.checked(data,10)
            self.assertEqual(stats["path"],"planning")
            self.assertEqual(int(stats["horizon"]),t)
            self.assertLessEqual(int(stats["transport_bound"]),t)

    def test_no_answer_without_model(self):
        flags=("--no-affine","--no-hall")
        self.checked(base.encode(*shifts(34,broken=True)),0,args=flags)
        self.checked(base.encode(*shifts(65)),0,args=flags)
        self.checked(base.encode(*shifts(33)),0,args=(*flags,"--no-planning"))
        n,rows=windows(4,17)
        # A non-projected constraint invalidates every proposal.
        rows.extend([[n+1,n+2],[-n-1,n+2],[n+1,-n-2],[-n-1,-n-2]])
        self.checked(base.encode(n+2,rows),0,args=("--no-affine","--no-graph"))


if __name__=="__main__":
    unittest.main()
