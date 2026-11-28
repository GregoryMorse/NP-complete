"""Semantic recognition includes every tiny Boolean relation and all raw fibers."""
from itertools import product
from random import Random
import unittest

from np.model import CNF
from np.reductions import cnf_to_3cnf
from np.preprocessing.or_unfold import (UnfoldLimits,inspect_gadget,inspect_or_gadget,
    find_or_gadgets,find_gadgets,unfold_exact_or_gadgets)


def models(p):return {w for w in product((False,True),repeat=p.nvars) if p.accepts(w)}


class GadgetUnfoldTests(unittest.TestCase):
    def audit(self,c):
        original=models(c.original);compressed=models(c.compressed)
        self.assertEqual(c.predicted_size,c.compressed.size)
        self.assertEqual(c.predicted_parameters,c.compressed.parameters)
        self.assertEqual({c.project(w) for w in original},compressed)
        self.assertEqual(sum(c.weight(w) for w in compressed),len(original))
        for w in original:
            image,tag=c.decompose(w)
            self.assertEqual(c.extend(image,tag),w)
        for w in compressed:
            for tag in range(c.weight(w)):
                self.assertEqual(c.decompose(c.extend(w,tag)),(w,tag))
            with self.assertRaises(ValueError):c.extend(w,c.weight(w))
        if c.extension_factor is not None:self.assertEqual(c.recover_original_count(len(compressed)),len(original))
        else:
            with self.assertRaises(ValueError):c.recover_original_count(len(compressed))
        if c.counting=='bijective':
            r=c.as_reduction()
            self.assertEqual({r.encode(w) for w in original},compressed)
            for w in compressed:self.assertEqual(r.encode(r.decode(w)),w)
        else:
            with self.assertRaises(ValueError):c.as_reduction()
        return c

    def test_every_boolean_relation_with_two_ports_and_one_private_bit(self):
        # Every 3-bit truth table, as the CNF of its forbidden assignments.
        universe=list(product((False,True),repeat=3))
        for truth in range(256):
            rows=tuple(tuple(-(i+1) if value else i+1 for i,value in enumerate(w))
                       for j,w in enumerate(universe) if not truth & (1<<j))
            source=CNF(3,rows)
            c=inspect_gadget(source,(3,));self.assertIsNotNone(c);self.audit(c)
            or_c=inspect_or_gadget(source,(3,))
            if or_c is not None:self.audit(or_c)

    def test_parsimonious_uniform_and_nonuniform_on_same_or4(self):
        source=CNF(4,((1,2,3,4),))
        exact=cnf_to_3cnf(source).target
        c=self.audit(inspect_or_gadget(exact,(5,)))
        self.assertEqual(c.counting,'bijective');self.assertEqual(len(models(c.compressed)),15)
        strict=CNF(6,exact.clauses)
        c=self.audit(inspect_or_gadget(strict,(5,6)))
        self.assertEqual(c.extension_factor,2);self.assertEqual(len(models(strict)),30)
        decision=cnf_to_3cnf(source,parsimonious=False).target
        c=self.audit(inspect_or_gadget(decision,(5,)))
        self.assertEqual(c.counting,'weighted_extension');self.assertEqual(len(models(decision)),24)
        self.assertEqual(sorted({len(f) for f in c.fibers}),[0,1,2])

    def test_accidental_integer_ratio_is_not_uniform_and_xor_is_recognized(self):
        # a iff y OR z: public a has fibers 1 and 3, total ratio 4/2=2.
        f=CNF(3,((-1,2,3),(1,-2),(1,-3)))
        c=self.audit(inspect_or_gadget(f,(2,3)))
        self.assertEqual(c.extension_factor,None);self.assertEqual(tuple(map(len,c.fibers)),(1,3))
        xor=CNF(3,((-1,-2,-3),(-1,2,3),(1,-2,3),(1,2,-3),(3,)))
        c=self.audit(inspect_gadget(xor,(3,)))
        self.assertEqual(c.semantic_kind,'xor');self.assertEqual(c.counting,'bijective')
        self.assertIsNone(inspect_or_gadget(xor,(3,)))
        search=find_gadgets(xor,protected=(1,2))
        self.assertTrue(search.complete);self.assertEqual(search.candidates[0].semantic_kind,'xor')

    def test_redundant_gadgets_aliases_signed_renaming_and_all_occurrences(self):
        base=cnf_to_3cnf(CNF(4,((1,-2,3,-4),))).target
        f=CNF(6,base.clauses+((-5,6),(5,-6),base.clauses[0],(5,-5)))
        self.audit(inspect_or_gadget(f,(5,6)))
        rng=Random(12)
        for _ in range(20):
            perm=list(range(1,7));rng.shuffle(perm);signs=[rng.choice((-1,1)) for _ in perm]
            rows=[tuple((1 if lit>0 else -1)*perm[abs(lit)-1]*signs[abs(lit)-1] for lit in row) for row in f.clauses]
            rng.shuffle(rows)
            self.audit(inspect_or_gadget(CNF(6,tuple(rows)),(perm[4],perm[5])))
        # Extra occurrence is included: forcing the old output changes projection to a OR b.
        expanded=cnf_to_3cnf(CNF(4,((1,2,3,4),))).target
        c=self.audit(inspect_or_gadget(CNF(5,expanded.clauses+((5,),)),(5,)))
        self.assertEqual(c.wide_clause,(1,2))

    def test_published_gate_environment_counterexample_retains_unsatisfiability(self):
        # Fleury/Biere, Mining definitions with Kittens, Section 8.1: x,a,b,c.
        f=CNF(4,((1,3),(-1,2),(-1,-2,-3),(1,-2),(-2,4),(2,-3),(3,-4)))
        self.assertFalse(models(f))
        c=self.audit(inspect_gadget(f,(1,)))
        self.assertFalse(models(c.compressed))
        self.assertEqual(c.semantic_kind,'xor')

    def test_exact_pipeline_reverses_every_prefix_through_eight_and_preserves_free_variables(self):
        for k in range(4,9):
            f=CNF(k,(tuple(range(1,k+1)),));expanded=cnf_to_3cnf(f).target
            result=unfold_exact_or_gadgets(expanded,protected=tuple(range(1,k+1)))
            self.assertEqual(result.reduced,f)
            self.assertFalse(result.budget_exhausted)
            for original in models(expanded):self.assertEqual(result.extend(result.project(original)),original)
            for w in models(f):
                self.assertEqual(result.project(result.extend(w)),w)
                self.assertEqual(result.extend(w),cnf_to_3cnf(f).encode(w))
        f5=cnf_to_3cnf(CNF(5,((1,2,3,4,5),))).target
        bounded=unfold_exact_or_gadgets(f5,protected=(1,2,3,4,5),limits=UnfoldLimits(max_output_width=4))
        self.assertEqual(bounded.reduced.parameters['k'],4)
        self.assertEqual(len(models(bounded.reduced)),31)
        unchanged=unfold_exact_or_gadgets(f5,protected=(1,2,3,4,5),limits=UnfoldLimits(max_output_width=3))
        self.assertEqual(unchanged.reduced,f5)
        shifted=unfold_exact_or_gadgets(CNF(2,((1,),)),protected=(2,))
        self.assertEqual(shifted.public_variables,(2,));self.assertEqual(shifted.translate_assumptions((2,-2)),(1,-1))
        with self.assertRaises(ValueError):shifted.translate_assumptions((1,))
        with self.assertRaises(ValueError):shifted.translate_assumptions((0,))
        f=CNF(6,((1,2,3,4),))
        result=unfold_exact_or_gadgets(cnf_to_3cnf(f).target,protected=tuple(range(1,7)))
        self.assertEqual(len(models(result.reduced)),60)

    def test_budgets_protected_variables_empty_and_unsat_boundaries(self):
        f=cnf_to_3cnf(CNF(4,((1,2,3,4),))).target
        self.assertIsNone(inspect_gadget(f,(5,),limits=UnfoldLimits(max_boundary=3)))
        search=find_or_gadgets(f,limits=UnfoldLimits(max_candidates=1))
        self.assertEqual(search.attempted,1);self.assertFalse(search.complete)
        self.assertTrue(find_or_gadgets(f,protected=(1,2,3,4)).complete)
        for private in ((),(5,5),(0,),(True,)):
            with self.assertRaises(ValueError):inspect_gadget(f,private)
        with self.assertRaises(ValueError):inspect_gadget(f,(5,),protected=(5,))
        with self.assertRaises(ValueError):UnfoldLimits(max_bits=17)
        with self.assertRaises(ValueError):find_or_gadgets(f,max_private=5)
        with self.assertRaises(ValueError):unfold_exact_or_gadgets(f,protected=(0,),max_rounds=0)
        c=self.audit(inspect_gadget(CNF(1,()),(1,)))
        self.assertEqual(c.extension_factor,2)
        self.audit(inspect_gadget(CNF(1,((1,),(-1,))),(1,)))
        result=unfold_exact_or_gadgets(CNF(0,()))
        self.assertEqual(result.reduced,CNF(0,()))
        self.assertFalse(result.budget_exhausted)


if __name__=='__main__':unittest.main()
