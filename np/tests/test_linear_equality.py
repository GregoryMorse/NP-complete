"""Complete native worlds, ordinary count contracts and typed fixture guards."""
from itertools import combinations_with_replacement,product
import json
from pathlib import Path
import unittest

from np.classic import BinaryILP
from np.encodings.linear_equality import append_free_bit,unit_rhs_equality,projected_xor_unit
from np.formal.check_linear_equality import check_record,reject_corruptions
from np.formal.check_narrow_ilp import check_fixtures as check_narrow,reject_corruptions as narrow_guards
from np.lab import models
from np.testing.linear_equality import cases,parameters

ROOT=Path(__file__).resolve().parents[1]


class LinearEqualityTests(unittest.TestCase):
    def test_complete_signed_inventory_native_models_exact_and_strict(self):
        inventory=cases()
        self.assertEqual(json.loads((ROOT/'fixtures/numeric/unit_rhs.json').read_text(encoding='utf-8')),
                         dict(schema_version=1,cases=inventory))
        self.assertEqual(len(inventory),1271)
        positive=zero=0
        for c in inventory:
            n=len(c['coefficient'])
            source={w for w in product((False,True),repeat=n)
                    if sum(a for a,b in zip(c['coefficient'],w) if b)==c['target']}
            positive+=bool(source);zero+=not source
            for division in (False,True):
                p=unit_rhs_equality(c['coefficient'],c['target'],division=division)
                target={w for w in product((False,True),repeat=p.nvars) if p.accepts(w)}
                wanted={w+(True,)+tag for w in source
                        for tag in (((False,),(True,)) if division else ((),))}
                self.assertEqual(target,wanted)
                self.assertEqual(set(models(p)),wanted)
                self.assertEqual(len(target),len(source)*(2 if division else 1))
                self.assertEqual(p.parameters['integer_payload_bits'],parameters(c,division)['payload_bits'])
                if division and source:self.assertGreater(len(target),len(source))
        self.assertEqual((positive,zero),(786,485))

    def test_actual_typed_inverse_examples_and_corruptions(self):
        examples=json.loads((ROOT/'formal/unit_rhs_examples.json').read_text(encoding='utf-8'))
        for row in examples:check_record(row)
        self.assertEqual(len(reject_corruptions(examples)),22)

    def test_projected_xor_worlds_and_ordinary_tag_inverses(self):
        rows=json.loads((ROOT/'formal/narrow_ilp_examples.json').read_text(encoding='utf-8'))
        stats=check_narrow('\n'.join(map(json.dumps,rows)))
        self.assertEqual(stats['target_valuations'],4088)
        self.assertEqual(stats['source_inverses'],1022)
        self.assertEqual(stats['target_inverses'],1022)
        self.assertEqual(len(narrow_guards(rows)),13)

    def test_generic_free_bit_for_all_tiny_signed_rows_and_empty_systems(self):
        checked=0
        for n in range(3):
            library=[(a,b) for a in product((-1,0,1),repeat=n) for b in (-1,0,1)]
            for m in range(3):
                for rows in combinations_with_replacement(library,m):
                    p=BinaryILP(n,[r[0] for r in rows],[r[1] for r in rows],5,4)
                    q=append_free_bit(p)
                    source=set(models(p));target=set(models(q))
                    self.assertEqual(target,{w+(tag,) for w in source for tag in (False,True)})
                    self.assertEqual((q.coefficient_bits,q.rhs_bits),(5,4))
                    self.assertEqual(q.parameters['nnz'],p.parameters['nnz'])
                    self.assertEqual(q.parameters['integer_payload_bits'],p.parameters['integer_payload_bits']+m*5)
                    checked+=1
        self.assertEqual(checked,471)

    def test_signed_validation_and_inputs_preserved(self):
        a=[0,-1,2];before=a.copy()
        unit_rhs_equality(a,-1,division=True)
        self.assertEqual(a,before)
        for coefficients,target,division in (([True],0,False),([1.0],0,False),([],True,False),([],0,1)):
            with self.assertRaises(ValueError):unit_rhs_equality(coefficients,target,division=division)
        for h in (-1,True,1.0):
            with self.assertRaises(ValueError):projected_xor_unit(h)
        with self.assertRaises(ValueError):append_free_bit(None)


if __name__=='__main__':unittest.main()
