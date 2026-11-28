"""Numeric witness/field boundaries and the precise projected lower-bound scope."""
import json
import contextlib
import io
from itertools import product
from pathlib import Path
import sys
import unittest
import tempfile
from unittest.mock import patch

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'formal'))
from check_numeric_ilp import check_record, reject_corruptions, INVENTORY
from check_projected_ilp import check_record as check_projected, reject_corruptions as projected_guards
from np.testing.numeric_ilp import cases, native, parameters, truth
from np.classic import BinaryILP


class NumericBridgeTests(unittest.TestCase):
    def test_registry_regeneration_retains_current_count_certification(self):
        from np.tools import build_k25_registry
        data=json.loads((ROOT/'reductions.json').read_text(encoding='utf-8'))
        with tempfile.TemporaryDirectory(prefix='numeric-registry-',dir=ROOT/'tmp') as folder:
            path=Path(folder)/'reductions.json'
            path.write_text(json.dumps(data),encoding='utf-8')
            with patch.object(build_k25_registry,'ROOT',Path(folder)),contextlib.redirect_stdout(io.StringIO()):
                build_k25_registry.main()
            self.assertEqual(json.loads(path.read_text(encoding='utf-8')),data)

    def test_complete_boundary_inventory_and_native_ordinary_bijections(self):
        self.assertEqual(json.loads((ROOT/'fixtures/numeric/ilp_bridges.json').read_text(encoding='utf-8'))['cases'],cases())
        self.assertEqual(len(INVENTORY),1617)
        for c in INVENTORY.values():
            for route in (('ilp','knapsack') if c['kind']=='sum' else ('ilp',)):
                p,r=native(c,route)
                n=len(c['upper']);source_models=set();target_models=set()
                for w in product((False,True),repeat=n):
                    self.assertEqual(p.accepts(w),truth(c,w))
                    if p.accepts(w):
                        source_models.add(w)
                        self.assertEqual(r.decode(r.encode(w)),w)
                        self.assertTrue(r.target.accepts(r.encode(w)))
                    if r.target.accepts(w):
                        target_models.add(w)
                        self.assertEqual(r.encode(r.decode(w)),w)
                self.assertEqual(source_models,target_models)
                if route=='ilp':
                    expected=parameters(c,route)
                    bA,bR=(c['bits'] if c['kind']=='sum' else
                           (max(c['bits'][:2]),max(c['bits'][2:])))
                    self.assertLessEqual(expected['coefficient_bits'],bA+1)
                    self.assertLessEqual(expected['rhs_bits'],bR+1)
                    self.assertLessEqual(expected['payload_bits'],2*n*(bA+1)+2*(bR+1))

    def test_typed_numeric_examples_and_all_corruptions(self):
        examples=json.loads((ROOT/'formal/numeric_ilp_examples.json').read_text(encoding='utf-8'))
        for row in examples:check_record(row)
        self.assertEqual(len(reject_corruptions(examples)),23)

    def test_actual_projected_matrices_exact_and_division_inverse_maps(self):
        examples=json.loads((ROOT/'formal/projected_ilp_examples.json').read_text(encoding='utf-8'))
        for row in examples:check_projected(row)
        self.assertEqual(len(projected_guards(examples)),12)
        self.assertEqual([len(row['sources']) for row in examples],[2,4,8,16,32])
        self.assertEqual([row['factor'] for row in examples],[1,2,4,8,16])
        self.assertTrue(all(len(row['sources'])//row['factor']==2 for row in examples))

    def test_no_small_signed_single_row_projects_to_xor(self):
        wanted=(False,True,True,False)
        for h in range(3):
            for a,b in product(range(-2,3),repeat=2):
                for private in product(range(-2,3),repeat=h):
                    for rhs in range(-4,5):
                        relation=tuple(any(a*x+b*y+sum(c*t for c,t in zip(private,tags))<=rhs
                                           for tags in product((False,True),repeat=h))
                                       for x,y in product((False,True),repeat=2))
                        self.assertNotEqual(relation,wanted)

    def test_nonprojective_codec_has_a_smaller_zero_row_target(self):
        target=BinaryILP(1,(),(),1,1)
        sources={(False,True),(True,False)}
        encode=lambda xy:(xy[0],)
        decode=lambda w:(w[0],not w[0])
        self.assertEqual({encode(s) for s in sources},{(False,),(True,)})
        for s in sources:
            self.assertTrue(target.accepts(encode(s)))
            self.assertEqual(decode(encode(s)),s)
        for w in ((False,),(True,)):
            self.assertEqual(encode(decode(w)),w)
        self.assertEqual(len(target.matrix),0)


if __name__=='__main__':unittest.main()
