"""Complete small-model checks for the mixed integer/circuit frontend."""
from itertools import product
import json
from pathlib import Path
import unittest

from np.model import CNF
from np.solvers import models
from np.testing.ilp_frontend import cases,native,parameters,accepts

ROOT=Path(__file__).resolve().parents[1]


class ILPFrontendTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):cls.inventory=cases()

    def audit(self,c,prefer,three,brute=True):
        p,r,circuit=native(c,prefer,three);expected=parameters(c,prefer,three)
        self.assertEqual((r.target.nvars,r.target.size.clauses,r.target.size.literals,r.target.parameters['k']),
                         tuple(expected[key] for key in ('N','M','L','K')))
        valid={w for w in product((False,True),repeat=c['n']) if accepts(c,w)}
        self.assertEqual({w for w in product((False,True),repeat=c['n']) if p.accepts(w)},valid)
        images={r.encode(w) for w in valid}
        for w in product((False,True),repeat=c['n']):
            if circuit is not None:
                image=circuit.evaluate(w)
                self.assertEqual(image[:c['n']],w)
                self.assertEqual(r.target.accepts(image),w in valid)
        actual=set(models(r.target));self.assertEqual(actual,images,c['id'])
        for w in valid:self.assertEqual(r.decode(r.encode(w)),w)
        for w in actual:self.assertEqual(r.encode(r.decode(w)),w)
        if brute and r.target.nvars<=10:
            self.assertEqual(actual,{w for w in product((False,True),repeat=r.target.nvars) if r.target.accepts(w)})
        strict=CNF(r.target.nvars+1,r.target.clauses)
        tagged=set(models(strict))
        self.assertEqual(tagged,{w+(tag,) for w in images for tag in (False,True)})
        self.assertEqual(len(tagged),2*len(actual))
        for w in tagged:self.assertEqual(r.encode(r.decode(w[:-1]))+(w[-1],),w)
        if valid:self.assertGreater(len(tagged),len(actual))
        return len(valid)

    def test_inventory_exhausts_declared_small_integer_rows(self):
        saved=json.loads((ROOT/'fixtures/circuits/ilp_frontend.json').read_text(encoding='utf-8'))
        self.assertEqual(saved,dict(schema_version=1,cases=self.inventory))
        self.assertEqual(len({c['id'] for c in self.inventory}),len(self.inventory))
        for n in range(4):
            alphabet=range(-2,3) if n<=2 else range(-1,2)
            expected=set()
            for row in product(alphabet,repeat=n):
                lo=sum(a for a in row if a<0);hi=sum(a for a in row if a>0)
                expected.update((row,rhs) for rhs in range(lo-1,hi+2))
            actual={(tuple(c['matrix'][0]),c['rhs'][0]) for c in self.inventory
                    if c['label']=='complete-small-single-row' and c['n']==n}
            self.assertEqual(actual,expected)
        from np.testing.fixtures import cases as portable_cases
        self.assertNotIn(self.inventory[0]['id'],portable_cases())

    def test_all_small_signed_rows_models_inverses_and_division(self):
        positive=negative=0
        for c in self.inventory:
            if c['label']!='complete-small-single-row':continue
            for prefer,three in product((False,True),repeat=2):
                good=self.audit(c,prefer,three);positive+=good>0;negative+=good==0
        self.assertGreater(positive,100);self.assertGreater(negative,100)

    def test_mixed_ordering_prefixes_free_coordinates_and_cube_boundaries(self):
        positive=negative=0;cube=False;omissions=0
        for c in self.inventory:
            if c['label']=='complete-small-single-row' or c['label'].startswith('wide-') or c['scope']=='cost':continue
            for prefer,three in product((False,True),repeat=2):
                good=self.audit(c,prefer,three);positive+=good>0;negative+=good==0
                if c['label']=='all-eight-ternary-clauses':self.assertEqual(good,0);cube=True
                if c['label']=='seven-ternary-clauses':self.assertEqual(good,1);omissions+=1
                if c['label']=='free-source-coordinates':self.assertEqual(good,2**c['n'])
                if 'impossible-' in c['label']:
                    _,r,_=native(c,prefer,three);self.assertEqual(r.target,CNF(0,((),)))
        self.assertTrue(cube);self.assertEqual(omissions,32)
        self.assertGreater(positive,100);self.assertGreater(negative,20)

    def test_wide_coefficients_and_huge_cost_only_declared_headers(self):
        widths=set();id_widths=set();profiles=0
        for c in self.inventory:
            if not c['label'].startswith('wide-') and c['scope']!='cost':continue
            for prefer,three in product((False,True),repeat=2):
                if c['scope']=='cost':
                    _,r,circuit=native(c,prefer,three)
                    self.assertIsNotNone(circuit)
                    self.assertEqual(r.target,CNF(c['n'],()))
                    for division in (False,True):
                        expected=parameters(c,prefer,three,division)
                        target=CNF(r.target.nvars+division,r.target.clauses)
                        self.assertEqual(target.nvars,expected['N'])
                        id_widths.add(target.parameters['variable_id_bits'])
                else:
                    self.audit(c,prefer,three,brute=False)
                    widths.add(max(sum(abs(a) for a in row).bit_length() for row in c['matrix']))
                profiles+=1
        self.assertTrue({65,128,129}<=widths);self.assertEqual(id_widths,{127,128,129});self.assertGreater(profiles,20)

    def test_modular_default_dominance_and_exact_arithmetic_only_savings(self):
        from np.classic import ilp_to_cnf
        improved=0
        for c in self.inventory:
            for three in (False,True):
                p,current,_=native(c,True,three)
                reference=ilp_to_cnf(p,width_three=three,encoding='arithmetic')
                a,b=current.target,reference.target
                self.assertLessEqual(a.nvars,b.nvars)
                self.assertLessEqual(a.size.clauses,b.size.clauses)
                self.assertLessEqual(a.size.literals,b.size.literals)
                vector=parameters(c,True,three)
                self.assertGreaterEqual(vector['A'],2*vector['T'])
                if not vector['impossible'] and vector['delta'] and not vector['C']:
                    widths=sum(row['width'] for row in vector['rows'] if row['kind']=='arithmetic')
                    self.assertEqual((b.nvars-a.nvars,b.size.clauses-a.size.clauses,b.size.literals-a.size.literals),
                                     (3*widths+2*vector['T'],10*widths+6*vector['T'],30*widths+20*vector['T']))
                    improved+=1
        self.assertGreater(improved,100)


if __name__=='__main__':unittest.main()
