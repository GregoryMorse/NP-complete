"""Model counts and spectra are checked without decoding source metadata."""
import json
from dataclasses import asdict
from itertools import combinations_with_replacement,permutations,product
from pathlib import Path
import unittest

from np.model import CNF
from np.reductions import cnf_to_3cnf
from np.research import or5_reencoding as codec
from np.research.component_recoding import isolated_clause_indices,recode_isolated_clauses
from np.research.or4_reencoding import bits
from np.optimality.cnf_spectra import (ThreeCubeProfile,clauses,masks,profiles,
    profile_from_clauses,three_clause_certificate,four_binary_certificate)

ROOT=Path(__file__).resolve().parents[1]


class OR5OptimalityTests(unittest.TestCase):
    def test_fixed_codec_all_assignments_and_strict_fibers(self):
        from collections import Counter
        source={bits(u,5) for u in range(32) if codec.SOURCE.accepts(bits(u,5))}
        target={bits(u,6) for u in range(64) if codec.TARGET.accepts(bits(u,6))}
        self.assertEqual((len(source),len(target)),(31,31))
        self.assertEqual(tuple(v for v in range(64) if codec.TARGET.accepts(bits(v,6))),codec.TARGET_CODES)
        self.assertEqual({codec.encode(w) for w in source},target)
        for w in source:self.assertEqual(codec.decode(codec.encode(w)),w)
        for w in target:self.assertEqual(codec.encode(codec.decode(w)),w)
        for u in range(32):
            if bits(u,5) not in source:
                with self.assertRaises(ValueError):codec.encode(bits(u,5))
        for u in range(64):
            if bits(u,6) not in target:
                with self.assertRaises(ValueError):codec.decode(bits(u,6))
        for callback,width in ((codec.encode,5),(codec.decode,6)):
            for invalid in ((False,)*(width-1),(False,)*(width+1),(0,)*width):
                with self.assertRaises(ValueError):callback(invalid)
        strict=CNF(7,codec.TARGET.clauses)
        fibers=Counter(codec.decode(bits(v,7)[:6]) for v in range(128) if strict.accepts(bits(v,7)))
        self.assertEqual(set(fibers),source);self.assertEqual(set(fibers.values()),{2})
        self.assertEqual(sum(fibers.values()),62)

    def test_signature_semantics_all_three_clause_formulas_on_four_variables(self):
        rows=tuple(clauses(4));truth=masks(4,rows);seen=set()
        for i,j,k in combinations_with_replacement(range(len(rows)),3):
            profile=profile_from_clauses((rows[i],rows[j],rows[k]))
            expected=(truth[i]&truth[j]&truth[k]).bit_count()
            self.assertEqual(profile.count()*2**(4-profile.union),expected)
            seen.add(profile)
        self.assertGreater(len(seen),100)
        self.assertEqual(three_clause_certificate()['profiles'],1672)
        from random import Random
        rng=Random(3105)
        for n in range(5,10):
            library=tuple(clauses(n));table=masks(n,library)
            for _ in range(500):
                ids=[rng.randrange(len(library)) for _ in range(3)]
                profile=profile_from_clauses(tuple(library[i] for i in ids))
                actual=(table[ids[0]] & table[ids[1]] & table[ids[2]]).bit_count()
                self.assertEqual(profile.count()*2**(n-profile.union),actual)
        disjoint=profile_from_clauses(((1,2,3),(4,5,6),(7,8,9)))
        self.assertEqual((disjoint.union,disjoint.count()),(9,343))


    def test_profile_rejections_and_unrealizable_sign_superset(self):
        impossible=ThreeCubeProfile(1,1,1,1,1,1,1,False,False,False)
        self.assertEqual(impossible.count(),-1)
        for values in [(0,0,0,1,0,0,0,True,True,True),
                       (1,1,1,0,0,0,0,False,True,True),
                       (4,0,0,0,0,0,0,True,True,True),
                       (1,1,1,1,1,1,1,0,True,True)]:
            with self.assertRaises(ValueError):ThreeCubeProfile(*values)
        for modulus in (0,1,2,1024,True):
            with self.assertRaises(ValueError):three_clause_certificate(modulus)
        with self.assertRaises(ValueError):three_clause_certificate(3)
        for malformed in [((1,1),(),()),((1,-1),(),()),((0,),(),()),((1,),())]:
            with self.assertRaises(ValueError):profile_from_clauses(malformed)

    def test_complete_four_binary_spectrum_and_saved_cores(self):
        current=dict(three_clause_core=three_clause_certificate(),four_binary_core=four_binary_certificate())
        saved=json.loads((ROOT/'research/or5_optimality.json').read_text(encoding='utf-8'))
        self.assertEqual(current,saved['cores'])
        self.assertEqual(current['four_binary_core']['formulas'],6913340)
        self.assertTrue(all(v<=0 or v%31 for v in current['three_clause_core']['count_spectrum']))
        self.assertTrue(all(v==0 or v%31 for v in current['four_binary_core']['count_spectrum']))


class OR5CompilerTests(unittest.TestCase):
    def audit(self,p):
        r=recode_isolated_clauses(p)
        sources={bits(u,p.nvars) for u in range(1<<p.nvars) if p.accepts(bits(u,p.nvars))}
        targets={bits(v,r.target.nvars) for v in range(1<<r.target.nvars) if r.target.accepts(bits(v,r.target.nvars))}
        self.assertEqual(r.predicted_size,r.target.size)
        self.assertEqual(r.metadata['predicted_parameters'],r.target.parameters)
        self.assertEqual(len(targets),len(sources));self.assertEqual({r.encode(w) for w in sources},targets)
        for w in sources:self.assertEqual(r.decode(r.encode(w)),w)
        for w in targets:self.assertEqual(r.encode(r.decode(w)),w)
        baseline=cnf_to_3cnf(p).target.size;saved=r.metadata['baseline_savings']
        self.assertEqual((baseline.variables-r.target.nvars,baseline.clauses-r.target.size.clauses,
                          baseline.literals-r.target.size.literals),(saved['variables'],saved['clauses'],saved['literals']))
        for u in range(1<<p.nvars):
            w=bits(u,p.nvars)
            if w not in sources:
                with self.assertRaises(ValueError):r.encode(w)
        for v in range(1<<r.target.nvars):
            w=bits(v,r.target.nvars)
            if w not in targets:
                with self.assertRaises(ValueError):r.decode(w)
        return r

    def test_every_signed_port_order_for_or5(self):
        for ports in permutations(range(1,6)):
            for signs in product((-1,1),repeat=5):
                p=CNF(5,(tuple(v*s for v,s in zip(ports,signs)),))
                r=self.audit(p)
                self.assertEqual((r.target.nvars,r.target.size.clauses,r.target.size.literals),(6,4,9))

    def test_boundary_mixed_components_free_variables_and_prefix_fallback(self):
        cases=[CNF(0,()),CNF(0,((),)),CNF(6,()),CNF(5,((1,2,3,4,5),())),
               CNF(6,((1,2,3,4,5),)),CNF(6,((1,2,3,4,5,6),)),
               CNF(9,((1,-2,3,-4),(5,6,-7,-8,9))),
               CNF(10,((1,2,3,4,5),(-6,-7,-8,-9,-10))),
               CNF(9,((1,2,3,4),(5,6,7,8,9),(5,))),
               CNF(5,((1,2,3,4,5),(1,))),CNF(4,((1,1,2,3,4),)),
               CNF(4,((1,-1,2,3,4),)),CNF(5,((1,2,3,4,5),(1,2,3,4,5)))]
        for p in cases:
            with self.subTest(problem=p):self.audit(p)
        for widths in ((3,),('4',),(True,)):
            with self.assertRaises(ValueError):isolated_clause_indices(CNF(0,()),widths)


if __name__=='__main__':unittest.main()
