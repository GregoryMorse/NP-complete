"""A 4 x 4 transport system with independently permuted clause order."""
from itertools import product
from random import Random
import unittest

from np.native_sat import route
from np.tests import test_native_frontend as base


def displaced(free=False, seed=3):
    size, steps = 4, 29
    cells = list(product(range(size), repeat=2))[1:]
    width = 8+4*len(cells)
    n = (steps+1)*width+1
    rows = [[n]]

    def pins(g,t,labels):
        values = [1,0,0,0]*2 + [j>>b&1 for j in labels for b in range(4)]
        literals = [(width*t+i+1)*(1 if v else -1) for i,v in enumerate(values)]
        rows.extend([-g,x] for x in literals)
        return literals

    pins(n,0,range(len(cells)))
    goals = []
    for t in (steps-2,steps):
        n += 1
        goals.append(n)
        literals = pins(n,t,reversed(range(len(cells))))
        rows.append([n,*(-x for x in literals[8:12])])
    if free:
        n += 1
        goals.append(n)
    rows.append(goals)

    for t in range(steps):
        controls = [n+1,n+2]
        n += 2
        for a in range(4):
            axis = a//2
            direction = 1 if a%2==0 else -1
            dx,dy = (direction,0) if not axis else (0,direction)
            stop = 4*axis+(3 if direction>0 else 0)
            n += 1
            g = n
            u,v = [x if a&(1<<i) else -x for i,x in enumerate(controls)]
            rows.extend([[-g,u],[-g,v],[g,-u,-v],[-g,-(t*width+stop+1)]])
            perm = [4*(i//4)+(i+(direction if i//4==axis else 0))%4 for i in range(8)]
            for x,y in cells:
                dest = ((x-dx)%4,(y-dy)%4)
                if dest==(0,0):
                    dest = ((-dx)%4,(-dy)%4)
                perm.extend(8+4*cells.index(dest)+i for i in range(4))
            for j,k in enumerate(perm):
                n += 1
                x,y = t*width+j+1,(t+1)*width+k+1
                rows.extend([[-g,n],[-n,x,-y],[-n,-x,y]])
    rng = Random(seed)
    rng.shuffle(rows)
    for row in rows:
        rng.shuffle(row)
    return n,rows


@unittest.skipUnless(route.FRONT.exists(),"build atlas-front")
class TransportHallTests(unittest.TestCase):
    checked = base.FrontTests.checked

    def test_hall(self):
        for seed in (3,17):
            stats = self.checked(base.encode(*displaced(seed=seed)),20)
            self.assertEqual(stats["path"],"transport-hall")
            self.assertEqual(int(stats["payments"]),30)
            self.assertGreater(int(stats["transport_bound"]),29)

    def test_escape(self):
        # A free disjunct defeats goal coverage even when the last
        # named target is too far. UNKNOWN must leave an empty file.
        self.checked(base.encode(*displaced(free=True)),0)
        self.checked(base.encode(*displaced()),0,args=("--no-planning",))
