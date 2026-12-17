"""Exhaustive count and witness tests for the signed double-edge family."""
from itertools import combinations, permutations, product
from hashlib import sha256
import json
from pathlib import Path
import unittest

from np.model import CNF
from np.preprocessing.double_matching import recover
from np.testing.solver_cases import disguise
from np.tools.atlas_parity_census import signs


def grid():
    long = [(1,2,3,4),(5,6,7,8),(1,2,5,6),(3,4,7,8)]
    mandatory = [(-a,-b) for row in long for a in row[:2] for b in row[2:]]
    optional = [(-a,-b) for a,b in combinations(range(1,9),2)
                if (a-1)//2+(b-1)//2==3]
    return long,mandatory,optional


class FiberTests(unittest.TestCase):
    def compare(self, p):
        grid = recover(p.nvars,iter(p.clauses))
        self.assertIsNotNone(grid)
        seen = set()
        for perm in permutations(range(2)):
            f = grid.fiber(perm)
            self.assertEqual((f.formula.nvars,f.formula.width_bound),(4,2))
            for bits in product((False,True),repeat=4):
                if not f.formula.accepts(bits):
                    with self.assertRaises(ValueError):
                        f.lift(bits)
                    continue
                model = f.lift(bits)
                self.assertNotIn(model,seen)
                self.assertEqual(grid.project(model),(perm,bits))
                seen.add(model)
        original = {bits for bits in product((False,True),repeat=8) if p.accepts(bits)}
        self.assertEqual(original,seen)
        return len(seen)

    def test_all_remote_exclusion_patterns(self):
        long,required,optional = grid()
        self.assertEqual(len(optional),8)
        for mask in range(256):
            extra = [c for i,c in enumerate(optional) if mask>>i & 1]
            p = CNF(8,tuple(long+required+extra))
            count = self.compare(disguise(p,mask+13))
            if mask==0:
                self.assertEqual(count,18)  # two matchings, three choices per active pair
            if mask==255:
                self.assertEqual(count,0)

    def test_self_exclusions_and_missing_guards(self):
        long,required,_ = grid()
        self.compare(CNF(8,tuple(long+required+[(-1,-1),(-1,-2),(-2,-2)])))
        for i in range(len(required)):
            self.assertIsNone(recover(8,long+required[:i]+required[i+1:]))
        for bad in ([],[()],[(1,)],[(1,2)],[(1,2,3)],[(1,1,3,4)],long[:3]):
            self.assertIsNone(recover(8,required+bad))
        self.assertIsNone(recover(8,long+required+[(2,-5)]))
        g = recover(8,long+required)
        with self.assertRaises(ValueError):
            g.fiber((0,0))
        with self.assertRaises(ValueError):
            g.project((False,)*8)
        with self.assertRaises(ValueError):
            g.project((True,)*8)

    def test_incidence_census(self):
        long,required,_ = grid()
        for rows,missing in ((long+required,0),(long+required[:-1],1)):
            data = [(" ".join(map(str,row))+" 0\n").encode() for row in rows]
            _,mixed,degrees,info = signs(data,8)
            self.assertEqual((mixed,degrees),(0,[(2,8)]))
            self.assertEqual(info["missing_parallel"],8)
            self.assertEqual(info["missing_cross"],missing)
        root = Path(__file__).parents[1]/"results"
        raw = json.loads((root/"atlas-graph-incidence.json").read_bytes())["records"]
        self.assertEqual(len(raw),2)
        for r in raw:
            self.assertEqual(sum(row[2] for row in r["width_negative_count"]),r["m"])
            self.assertFalse(any(r["upper_bounds"].values()))
        cfi = next(x for x in raw if x["n"]==8192)
        self.assertEqual(cfi["incidence"]["missing_cross"],0)
        self.assertEqual(cfi["incidence"]["pair_multiplicity"],[[2,4096]])
        self.assertEqual(cfi["incidence"]["color_sizes"],[64,64])
        report = json.loads((root/"atlas-double-matching.json").read_bytes())
        self.assertEqual([x["sha256"] for x in report["records"]],[x["sha256"] for x in raw])
        good,bad = report["records"]
        self.assertTrue(good["recognized"])
        self.assertEqual((good["order"],good["variables"],good["clauses"]),(64,128,3360))
        self.assertFalse(bad["recognized"])
        for name,digest in (("atlas-graph-incidence.json","96001a00e816669a02b99d6be7016dfdf1170450dfcaf8af87a136a97e56acf9"),
                            ("atlas-double-matching.json","72229f5d4aad965e6c6a440b2fc042d2ec50b5c2f038305097ab47412932d825")):
            self.assertEqual(sha256((root/name).read_bytes()).hexdigest(),digest)
