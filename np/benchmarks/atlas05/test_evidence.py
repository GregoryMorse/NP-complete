"""Counting, provenance and ablation invariants for the retired diagnostic."""
from itertools import product
import json
import unittest

from . import check
from .count import count


def models(n, rows):
    return [bits for bits in product(range(2),repeat=n)
            if all(any(bits[abs(l)-1]==(l>0) for l in row) for row in rows)]


class EvidenceTests(unittest.TestCase):
    def test_archive(self):
        check.validate()
        report=json.loads((check.HERE/"count.json").read_bytes())
        self.assertEqual(report["rank"],250)
        self.assertEqual(report["multiplicities"],{"1":190,"3":60})
        self.assertEqual(report["models"],3**60)

    def test_count_every_two_bit_function(self):
        # Exhaust all nonconstant two-variable truth tables and witness
        # choices, with a second coordinate and one unused variable.
        clauses=list(product((-1,1),(-2,2)))
        for mask in range(1,15):
            rows=[c for i,c in enumerate(clauses) if mask>>i&1]+[(3,)]
            answers=models(4,rows)
            for witness in answers:
                r=count(4,rows,witness)
                self.assertEqual((r["rank"],r["unused"],r["models"]),(2,1,len(answers)))

    def test_nonconstant_multiplicities(self):
        # (a AND b) XOR c = s and c = t are two independent equations.
        for s,t in product(range(2),repeat=2):
            rows=[tuple((i+1)*(-1 if x else 1) for i,x in enumerate(bits))
                  for bits in product(range(2),repeat=3)
                  if ((bits[0]&bits[1])^bits[2])!=s]
            rows.append((3 if t else -3,))
            answers=models(3,rows)
            self.assertEqual(len(answers),1 if s^t else 3)
            for witness in answers:
                self.assertEqual(count(3,rows,witness)["models"],len(answers))

    def test_reject_underdetermined_and_nonlinear(self):
        cycle=[(-1,2),(1,-2),(-2,3),(2,-3),(-3,1),(3,-1)]
        with self.assertRaisesRegex(ValueError,"rank"):
            count(3,cycle,[0,0,0])
        with self.assertRaises(ValueError):
            count(2,[(1,2),(1,),(2,)],[1,1])
        with self.assertRaisesRegex(ValueError,"falsified"):
            count(2,[(1,2)],[0,0])
        self.assertEqual(count(3,[],[0]*3)["models"],8)
