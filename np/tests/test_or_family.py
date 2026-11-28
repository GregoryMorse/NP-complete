"""Uniform algebraic codecs, complete tiny counts and large rank boundaries."""
from itertools import product
from random import Random
import unittest

from np.research.or_family import bits,code,or_codecs,plus_codec,prefix_codec,disjoint_or_codec,double_codec


class ORFamilyTests(unittest.TestCase):
    def audit(self,codec):
        source={bits(u,codec.arity) for u in range(1<<codec.arity) if codec.source.accepts(bits(u,codec.arity))}
        target={bits(u,codec.target.nvars) for u in range(1<<codec.target.nvars) if codec.target.accepts(bits(u,codec.target.nvars))}
        self.assertEqual(len(source),len(target));self.assertEqual(len(source),(1<<codec.arity)-1)
        self.assertEqual({codec.encode(w) for w in source},target)
        for w in source:self.assertEqual(codec.decode(codec.encode(w)),w)
        for w in target:self.assertEqual(codec.encode(codec.decode(w)),w)
        for u in range(1<<codec.target.nvars):
            w=bits(u,codec.target.nvars)
            if w not in target:
                with self.assertRaises(ValueError):codec.decode(w)
        with self.assertRaises(ValueError):codec.encode((False,)*codec.arity)

    def test_small_full_counts_and_all_inverse_laws(self):
        for k in (0,1,2,3,4,5,6,8,10,12):
            for codec in or_codecs(k):
                with self.subTest(k=k,name=codec.name):self.audit(codec)
        self.assertTrue(any(c.cost==(7,3,7,3) for c in or_codecs(6)))

    def test_plus_codecs_all_small_domains_and_crossing_objectives(self):
        for a in range(8):
            for style in ('star','two-edge') if a>=3 else ('star',):
                codec=plus_codec(a,style)
                targets={bits(u,a+1) for u in range(1<<(a+1)) if codec.target.accepts(bits(u,a+1))}
                self.assertEqual(len(targets),(1<<a)+1)
                self.assertEqual({codec.encode_index(i) for i in range(codec.cardinality)},targets)
                for i in range(codec.cardinality):self.assertEqual(codec.decode_index(codec.encode_index(i)),i)
        star=plus_codec(6,'star').target.size;twin=plus_codec(6,'two-edge').target.size
        self.assertLess(twin.clauses,star.clauses);self.assertGreater(twin.literals,star.literals)
        costs=[c.cost for c in or_codecs(12)]
        self.assertTrue(any(c[1]<d[1] and c[2]>d[2] for c in costs for d in costs))

    def test_large_indices_no_enumeration_and_power_of_two_variable_bound(self):
        rng=Random(876)
        for k in (16,24,32,64,128,1024):
            candidates=or_codecs(k)
            for codec in candidates:
                for u in {1,2,3,1<<(k-1),(1<<k)-1,rng.getrandbits(k) or 1}:
                    w=bits(u,k);encoded=codec.encode(w)
                    self.assertTrue(codec.target.accepts(encoded));self.assertEqual(codec.decode(encoded),w)
            if k & (k-1)==0:
                self.assertTrue(all(c.target.nvars<=k+k.bit_length()-2 for c in candidates))

    def test_or6_optimality_cores_and_guarded_generic_compiler(self):
        from np.optimality.cnf_spectra import two_clause_certificate
        from np.research.component_recoding import recode_isolated_clauses
        from itertools import permutations
        proof=two_clause_certificate(63)
        self.assertEqual(proof['formulas'],27495)
        import json
        from pathlib import Path
        saved=json.loads((Path(__file__).resolve().parents[1]/'research/or_family_cases.json').read_text(encoding='utf-8'))
        self.assertEqual(saved['or6_two_clause_core'],proof)
        for case in saved['cases']:
            self.assertEqual([c.target.parameters for c in or_codecs(case['arity'])],[c['parameters'] for c in case['codecs']])
        self.assertFalse(saved['all_arities_globally_optimal'])
        self.assertTrue(all(v==0 or v%63 for v in proof['count_spectrum']))
        strict=disjoint_or_codec(6,(3,2,2)).target
        from np.model import CNF
        strict=CNF(8,strict.clauses)
        self.assertEqual(sum(strict.accepts(bits(u,8)) for u in range(256)),126)
        rows=[tuple((i+1)*sign for i,sign in enumerate(signs)) for signs in product((-1,1),repeat=6)]
        rows.extend(permutations(range(1,7)))
        for row in rows:
            source=CNF(6,(tuple(row),));r=recode_isolated_clauses(source)
            target={bits(u,r.target.nvars) for u in range(1<<r.target.nvars) if r.target.accepts(bits(u,r.target.nvars))}
            inputs={bits(u,6) for u in range(64) if source.accepts(bits(u,6))}
            self.assertEqual(r.predicted_size,r.target.size);self.assertEqual(r.metadata['predicted_parameters'],r.target.parameters)
            self.assertEqual(len(target),63);self.assertEqual({r.encode(w) for w in inputs},target)
            for w in target:self.assertEqual(r.encode(r.decode(w)),w)
        for k in (7,8,10,12):
            source=CNF(k,(tuple(range(1,k+1)),))
            for objective in ('clauses','literals','width'):
                r=recode_isolated_clauses(source,objective=objective)
                self.assertEqual(r.predicted_size,r.target.size);self.assertEqual(r.metadata['predicted_parameters'],r.target.parameters)
                for u in (1,2,(1<<k)-1,1<<(k-1)):
                    w=bits(u,k);self.assertEqual(r.decode(r.encode(w)),w)
        with self.assertRaises(ValueError):recode_isolated_clauses(CNF(0,()),objective='unknown')

    def test_type_domains_empty_model_and_bad_target_witnesses(self):
        for k in (-1,True,1.5):
            with self.assertRaises(ValueError):or_codecs(k)
            with self.assertRaises(ValueError):prefix_codec(k)
        plus_codec(3,'star')
        for args in ((True,'star'),(-1,'star'),(2,'two-edge'),(3,'unknown')):
            with self.assertRaises(ValueError):plus_codec(*args)
        c=plus_codec(3)
        for i in (-1,9,True):
            with self.assertRaises(ValueError):c.encode_index(i)
        with self.assertRaises(ValueError):c.decode_index((False,)*4)
        with self.assertRaises(ValueError):disjoint_or_codec(5,(3,2))
        with self.assertRaises(ValueError):double_codec(or_codecs(4)[0],plus_codec(3))
        for codec in or_codecs(4):
            with self.assertRaises(ValueError):codec.encode((1,)*4)
            with self.assertRaises(ValueError):codec.decode((True,)*(codec.target.nvars+1))


if __name__=='__main__':unittest.main()
