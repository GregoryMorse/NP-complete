"""All-arity recurrences, independent tree counts and certificate boundaries."""
from dataclasses import replace
from itertools import combinations_with_replacement,product
from random import Random
import unittest

from np.model import CNF
from np.research.or_family import (bits,code,or_codecs,_or_states,plus_codec,prefix_codec,
    successor_codec,binary_recurrence_codec,binary_recurrence_parameters,double_codec)
from np.research.isolation import isolate_by_units,replay_isolation
from np.testing.forest_cnf import count_models


class ORRecurrenceTests(unittest.TestCase):
    def test_every_tiny_successor_model_and_inverse_independently(self):
        for k in range(1,8):
            for child in or_codecs(k):
                lift=successor_codec(child)
                n,m,l,_=child.cost;r=len(child.isolation.pins)
                self.assertEqual(lift.cost,(n+2,m+r+1,l+2*r+2,max(2,child.cost[3])))
                self.assertEqual(len(lift.isolation.pins),1)
                replay_isolation(lift.target,lift.isolation)
                sources={bits(u,k+1) for u in range(1,1<<(k+1))}
                targets={bits(v,lift.target.nvars) for v in range(1<<lift.target.nvars) if lift.target.accepts(bits(v,lift.target.nvars))}
                self.assertEqual(len(targets),2*((1<<k)-1)+1)
                self.assertEqual({lift.encode(w) for w in sources},targets)
                strict=CNF(lift.target.nvars+1,lift.target.clauses)
                fibers={}
                for v in range(1<<strict.nvars):
                    w=bits(v,strict.nvars)
                    if strict.accepts(w):
                        original=lift.decode(w[:-1]);fibers[original]=fibers.get(original,0)+1
                self.assertEqual(set(fibers),sources);self.assertEqual(set(fibers.values()),{2})
                for w in sources:self.assertEqual(lift.decode(lift.encode(w)),w)
                for w in targets:self.assertEqual(lift.encode(lift.decode(w)),w)
                with self.assertRaises(ValueError):lift.encode((False,)*(k+1))
        with self.assertRaises(ValueError):successor_codec(prefix_codec(0))
        zero=double_codec(prefix_codec(0),plus_codec(0))
        self.assertIsNone(zero.isolation)
        self.assertFalse(any(zero.target.accepts(bits(v,zero.target.nvars)) for v in range(1<<zero.target.nvars)))
        with self.assertRaises(ValueError):zero.encode(())

    def test_closed_forms_and_large_forest_counts_without_model_enumeration(self):
        rng=Random(731)
        for k in list(range(1,66))+[127,128,255,256,511,512,1023,1024,4095,4096,8191,8192]:
            codec=binary_recurrence_codec(k);p=binary_recurrence_parameters(k)
            self.assertEqual(codec.cost,(p['n'],p['m'],p['L'],p['k']))
            self.assertEqual(len(codec.isolation.pins),p['pins'])
            self.assertEqual(p['n'],p['m']+p['pins'])
            self.assertLessEqual(p['n']+1,k+2*p['depth'])
            self.assertEqual(count_models(codec.target),(1<<k)-1)
            self.assertTrue(replay_isolation(codec.target,codec.isolation))
            for u in {1,2,1<<(k-1),(1<<k)-1,rng.getrandbits(k) or 1}:
                if u>=1<<k:continue
                w=bits(u,k);image=codec.encode(w)
                self.assertTrue(codec.target.accepts(image));self.assertEqual(codec.decode(image),w)
        for bad in (0,-1,True,1.5):
            with self.assertRaises(ValueError):binary_recurrence_codec(bad)
            with self.assertRaises(ValueError):binary_recurrence_parameters(bad)

    def test_forest_oracle_against_complete_raw_binary_formula_spaces(self):
        for n in range(4):
            literals=[i for v in range(1,n+1) for i in (v,-v)]
            rows=[()]+[(a,) for a in literals]+list(combinations_with_replacement(literals,2))
            for size in range(3):
                for formula in combinations_with_replacement(rows,size):
                    f=CNF(n,formula)
                    self.assertEqual(count_models(f),sum(f.accepts(bits(u,n)) for u in range(1<<n)))
        for formula in (((1,2),(2,3),(1,3)),((1,2,3),)):
            with self.assertRaises(ValueError):count_models(CNF(3,formula))
        self.assertEqual(count_models(CNF(300,())),1<<300)

    def test_isolation_reasons_and_context_sensitive_frontiers(self):
        for k in range(1,17):
            for codec in _or_states(k):
                corner=codec.isolation;self.assertTrue(replay_isolation(codec.target,corner))
                if codec.target.nvars<=8:
                    matches=[bits(v,codec.target.nvars) for v in range(1<<codec.target.nvars)
                        if codec.target.accepts(bits(v,codec.target.nvars)) and all(bits(v,codec.target.nvars)[abs(p)-1]==(p>0) for p in corner.pins)]
                    self.assertEqual(matches,[corner.values])
        # A strict local dominance reversal after the next counted lift.
        a=next(c for c in _or_states(10) if c.cost==(12,8,19,3) and len(c.isolation.pins)==4)
        b=next(c for c in _or_states(10) if c.cost==(12,9,19,3) and len(c.isolation.pins)==3)
        self.assertTrue(all(x<=y for x,y in zip(a.cost,b.cost)))
        self.assertEqual(successor_codec(a).cost,(14,13,29,3))
        self.assertEqual(successor_codec(b).cost,(14,13,27,3))
        for child in (a,b):
            self.assertEqual(sum(child.target.accepts(bits(v,12)) for v in range(4096)),1023)
        valid=isolate_by_units(CNF(3,((1,2),(-2,3))),(-1,))
        self.assertTrue(replay_isolation(CNF(3,((1,2),(-2,3))),valid))
        for changed in (replace(valid,trace=()),replace(valid,values=(1,1,1)),replace(valid,trace=((1,99),))):
            with self.assertRaises(ValueError):replay_isolation(CNF(3,((1,2),(-2,3))),changed)
        for f,pins in ((CNF(1,()),()),(CNF(1,((),)),()),(CNF(1,()),(1,-1)),(CNF(1,()),(True,))):
            with self.assertRaises(ValueError):isolate_by_units(f,pins)
        self.assertTrue(replay_isolation(CNF(1,((1,1),)),isolate_by_units(CNF(1,((1,1),)),())))


if __name__=='__main__':unittest.main()
