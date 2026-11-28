"""Ordinary models, both inverse maps and raw counts for the production policy."""
from itertools import product
import unittest

from np.encodings.partition_forward import partition_plan
from np.families.numeric import SubsetSum
from np.lab import models
from np.transforms.numeric import sum_to_partition,sum_to_partition_reference


def instance(a,t,padding=0):
    return SubsetSum(a,t,max(1,max(a,default=0).bit_length())+padding,
        max(1,t.bit_length())+padding)


class PartitionForwardTests(unittest.TestCase):
    def verify(self,p):
        reduction=sum_to_partition(p);q=reduction.target;reference=sum_to_partition_reference(p);old=reference.target
        source=list(models(p));target=list(models(q))
        old_models=list(models(old))
        self.assertEqual({reference.encode(w) for w in source},set(old_models))
        for w in old_models:self.assertEqual(reference.encode(reference.decode(w)),w)
        worlds=list(product((False,True),repeat=len(q.items)))
        raw=[w for w in worlds if 2*sum(a for a,b in zip(q.items,w) if b)==sum(q.items)]
        self.assertEqual({w for w in worlds if q.accepts(w)},set(target))
        self.assertEqual({reduction.encode(w) for w in source},set(target))
        self.assertEqual(len(target),len(source))
        for w in source:self.assertEqual(reduction.decode(reduction.encode(w)),w)
        for w in target:self.assertEqual(reduction.encode(reduction.decode(w)),w)
        self.assertEqual(len(raw),(2 if q.items else 1)*len(source))
        if source and q.items:self.assertGreater(len(raw),len(source))
        self.assertLessEqual(q.parameters['integer_payload_bits'],old.parameters['integer_payload_bits'])
        self.assertLessEqual(q.parameters['integer_payload_bits'],
            (2*len(p.items)+2)*(4*len(p.items)+p.item_bits+p.target_bits+2))
        return partition_plan(p).mode

    def test_complete_small_worlds_exact_and_raw_contracts(self):
        modes=set();count=0
        for n in range(5):
            for a in product(range(3),repeat=n):
                for t in range(sum(a)+2):
                    modes.add(self.verify(instance(a,t)));count+=1
        self.assertEqual(count,668)
        self.assertEqual(modes,{'empty','false','free_three','reference','single_low','single_high'})

    def test_named_branches_padding_and_wide_boundaries(self):
        for a,t,mode in [((),0,'empty'),((),1,'false'),((0,0,0),0,'free_three'),
            ((1,2,3),1,'single_low'),((1,2,3),5,'single_high'),((1,1),1,'reference'),
            ((4,4),4,'reference'),((1,)*6,3,'parity2')]:
            for padding in (0,128):self.assertEqual(self.verify(instance(a,t,padding)),mode)
        for e in (7,31,63,127,128):
            a=(0,(1<<e)-1,1<<e,0)
            for t in (0,(1<<e)-1,1<<e,sum(a),sum(a)+1):self.verify(instance(a,t,2))

    def test_frozen_reference_and_smaller_fixed_target(self):
        p=instance((0,0,0),0,17)
        self.assertEqual(sum_to_partition_reference(p).target.items,(14,14,1,1,3,3,9,9))
        self.assertEqual(sum_to_partition(p).target.items,(1,1,2,2,2,3,3))
        self.assertEqual(sum_to_partition(p).target.parameters['integer_payload_bits'],14)
        self.assertEqual(sum_to_partition_reference(instance((),0)).target.items,(1,1))
        self.assertEqual(sum_to_partition(instance((),0)).target.items,())

    def test_invalid_witnesses_reject_before_reconstruction(self):
        r=sum_to_partition(instance((0,0,0),0))
        for w in ((False,False),(0,False,False),(False,False,False,False)):
            with self.assertRaises(ValueError):r.encode(w)
        for w in ((),(False,)*7,(True,)*7,(0,True,False,True,True,True,False)):
            with self.assertRaises(ValueError):r.decode(w)


if __name__=='__main__':unittest.main()
