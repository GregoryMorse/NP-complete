"""Complete small model tests for actual word/comparison emitters and contracts."""
from itertools import product
import json
from pathlib import Path
import unittest

from np.circuits import CircuitCNF
from np.model import CNF
from np.testing.arithmetic_circuits import cases, native, oracle, literal, vector

ROOT=Path(__file__).resolve().parents[1]


class ArithmeticCircuitTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.inventory=cases()

    def audit(self,case):
        circuit,ports=native(case);target=circuit.finish()
        self.assertEqual((target.nvars,target.size.clauses,target.size.literals),vector(case))
        images=set()
        for bits in product((False,True),repeat=case['n']):
            image=circuit.evaluate(bits);reference=oracle(case,bits)
            self.assertEqual(image[:case['n']],bits)
            self.assertEqual(target.accepts(image),reference['accepted'])
            if reference['sum_value'] is not None:
                self.assertEqual(sum(int(literal(lit,image))<<i for i,lit in enumerate(ports['sums'])),reference['sum_value'])
            if ports['carry']:self.assertEqual(literal(ports['carry'],image),reference['carry_value'])
            if ports['equal']:self.assertEqual(literal(ports['equal'],image),reference['equal_value'])
            if reference['accepted']:images.add(image)
        models={w for w in product((False,True),repeat=target.nvars) if target.accepts(w)}
        self.assertEqual(models,images,case['id'])
        for w in models:
            self.assertEqual(circuit.evaluate(w[:case['n']]),w)
        strict=CNF(target.nvars+1,target.clauses)
        tagged={w for w in product((False,True),repeat=strict.nvars) if strict.accepts(w)}
        self.assertEqual(tagged,{w+(tag,) for w in images for tag in (False,True)})
        self.assertEqual(len(tagged),2*len(models))
        for w in tagged:self.assertEqual(circuit.evaluate(w[:case['n']])+(w[-1],),w)
        if models:self.assertGreater(len(tagged),len(models))
        return bool(models)

    def test_reusable_inventory_exhausts_stated_small_word_spaces(self):
        saved=json.loads((ROOT/'fixtures/circuits/arithmetic_circuits.json').read_text(encoding='utf-8'))
        self.assertEqual(saved,dict(schema_version=1,cases=self.inventory))
        # Operational circuit records have their own schema; they must not
        # enter the generic portable counted-problem fixture loader.
        from np.testing.fixtures import cases as portable_cases
        self.assertNotIn(self.inventory[0]['id'],portable_cases())
        self.assertEqual(len({c['id'] for c in self.inventory}),len(self.inventory))
        words={(tuple(c['left']),tuple(c['right'])) for c in self.inventory
               if c['kind']=='word' and c['mode']=='false' and c['n']==1 and len(c['left'])==2 and not c['extra']}
        self.assertEqual(words,{(flat[:2],flat[2:]) for flat in product((1,2,-2,-1),repeat=4)})
        comparisons={(tuple(c['left']),c['bound']) for c in self.inventory
                     if c['kind']=='compare' and c['mode']=='false' and c['n']==1 and len(c['left'])==3 and not c['extra']}
        self.assertEqual(comparisons,{(word,b) for word in product((1,2,-2,-1),repeat=3) for b in range(8)})
        self.assertEqual({c['target_mode'] for c in self.inventory},{'complete','samples','cost'})
        self.assertTrue(any(c['op']=='zero' and c['n']==0 for c in self.inventory))

    def test_words_all_small_models_both_inverses_and_known_division(self):
        positives=negatives=0
        for c in self.inventory:
            if c['kind']=='word' and c['n']<=1 and len(c['left'])<=2:
                good=self.audit(c);positives+=good;negatives+=not good
        self.assertGreater(positives,300);self.assertGreater(negatives,300)

    def test_unsigned_comparisons_all_words_bounds_and_initial_flags(self):
        positives=negatives=0
        for c in self.inventory:
            if c['kind']=='compare' and c['n']<=1 and len(c['left'])<=3:
                good=self.audit(c);positives+=good;negatives+=not good
        self.assertGreater(positives,300);self.assertGreater(negatives,300)

    def test_sum_comparison_and_explicit_failed_no_overflow_premise(self):
        positives=negatives=0;counterexample=False
        for c in self.inventory:
            if c['kind']=='sum_le' and c['n']<=1 and len(c['left'])<=2:
                good=self.audit(c);positives+=good;negatives+=not good
                if c['n']==0 and c['left']==[-1] and c['right']==[-1] and c['bound']==0 and not c['extra']:
                    expected=oracle(c,());self.assertEqual(expected['total'],2)
                    self.assertTrue(expected['accepted']);self.assertFalse(expected['total']<=c['bound'])
                    counterexample=True
        self.assertTrue(counterexample)
        self.assertGreater(positives,20);self.assertGreater(negatives,100)

    def test_empty_zero_blocks_and_all_eight_ternary_clauses(self):
        selected=[c for c in self.inventory if c['kind']=='identity' or len(c['extra'])==8]
        self.assertGreaterEqual(len(selected),19)
        for c in selected:self.audit(c)
        for n in (0,3):
            c=CircuitCNF(n,constant=False)
            self.assertEqual(c.add_words((),()),())
            c.at_most_constant((),0)
            self.assertEqual(c.finish(),CNF(n,()))

    def test_atomic_input_validation_and_large_width_fields(self):
        c=CircuitCNF(2)
        for left,right in [((1,4),(1,1)),((1,1),(1,0)),((1,),(1,1)),((True,),(1,)),((1,),(1.0,))]:
            before=c.next_variable,list(c.clauses),list(c.gates)
            with self.assertRaises(ValueError):c.add_words(left,right)
            self.assertEqual((c.next_variable,c.clauses,c.gates),before)
        for word,bound in [((1,0),0),((1,4),0),((1,2),True),((1,2),1.0),((1,),-1),((1,),2)]:
            before=c.next_variable,list(c.clauses),list(c.gates)
            with self.assertRaises(ValueError):c.at_most_constant(word,bound)
            self.assertEqual((c.next_variable,c.clauses,c.gates),before)
        missing=CircuitCNF(1,constant=False)
        with self.assertRaises(ValueError):missing.add_words((1,),(1,))
        with self.assertRaises(ValueError):missing.at_most_constant((1,),0)
        self.assertEqual(missing.finish(),CNF(1,()))
        widths=set();id_widths=set()
        for case in self.inventory:
            if case['target_mode']=='complete':continue
            circuit,ports=native(case);target=circuit.finish()
            self.assertEqual((target.nvars,target.size.clauses,target.size.literals),vector(case))
            if case['target_mode']=='cost':
                id_widths.add(target.parameters['variable_id_bits']);continue
            widths.add(len(case['left']))
            for bits in product((False,True),repeat=case['n']):
                image=circuit.evaluate(bits);expected=oracle(case,bits)
                self.assertEqual(target.accepts(image),expected['accepted'])
                if ports['sums']:
                    self.assertEqual(sum(int(literal(lit,image))<<i for i,lit in enumerate(ports['sums'])),expected['sum_value'])
                if ports['carry']:self.assertEqual(literal(ports['carry'],image),expected['carry_value'])
                if ports['equal']:self.assertEqual(literal(ports['equal'],image),expected['equal_value'])
        self.assertTrue({65,128,129}<=widths);self.assertEqual(id_widths,{128,129})


if __name__=='__main__':unittest.main()
