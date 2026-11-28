"""Independent full truth sets, ordinary codecs and weighted-row costs."""
from itertools import product
import random
import unittest
from unittest.mock import patch

from np.classic import BinaryILP, cnf_to_ilp, ilp_to_cnf, signed_bits
from np.encodings.weighted_rows import classify_row
from np.formulas import evaluate_formula, formula_spec, entry_for_reduction, predict_parameters
from np.lab import models, count
from np.model import CNF


def problem(row, rhs):
    return BinaryILP(len(row),(tuple(row),),(rhs,),signed_bits(row),signed_bits((rhs,)))


def words(n):
    return product((False,True),repeat=n)


def clause_truth(clause, valuations):
    return tuple(any(w[abs(lit)-1]==(lit>0) for lit in clause) for w in valuations)


class WeightedRowTests(unittest.TestCase):
    def audit(self,reduction,*,complete=False):
        source={w for w in words(reduction.source.nvars) if reduction.source.accepts(w)}
        target={w for w in words(reduction.target.nvars) if reduction.target.accepts(w)} if complete else set(models(reduction.target))
        self.assertEqual(len(source),len(target))
        self.assertEqual({reduction.encode(w) for w in source},target)
        for w in source:self.assertEqual(reduction.decode(reduction.encode(w)),w)
        for w in target:self.assertEqual(reduction.encode(reduction.decode(w)),w)
        entry=entry_for_reduction(reduction)
        self.assertEqual(reduction.target.parameters,predict_parameters(entry,reduction.source))
        self.assertEqual(reduction.target.parameters,evaluate_formula(formula_spec(entry),entry,reduction.source))

    def test_complete_recognition_against_every_signed_clause(self):
        profiles=worlds=0
        for n in range(5):
            valuations=tuple(words(n))
            library={tuple(True for _ in valuations)}
            for signs in product((-1,0,1),repeat=n):
                clause=tuple(s*(i+1) for i,s in enumerate(signs) if s)
                library.add(clause_truth(clause,valuations))
            for row in product(range(-3,4),repeat=n):
                lower=sum(a for a in row if a<0);upper=sum(a for a in row if a>0)
                for rhs in range(lower-1,upper+2):
                    found=classify_row(row,rhs)
                    actual=tuple(sum(a*b for a,b in zip(row,w))<=rhs for w in valuations)
                    if found.kind=='general':self.assertNotIn(actual,library)
                    else:
                        predicted=(tuple(True for _ in valuations) if found.kind=='true' else
                                   tuple(False for _ in valuations) if found.kind=='false' else clause_truth(found.clause,valuations))
                        self.assertEqual(actual,predicted)
                    profiles+=1;worlds+=len(valuations)
        self.assertEqual((profiles,worlds),(26811,402345))

    def test_all_small_rows_both_encodings_and_ordinary_model_inverses(self):
        for n in range(3):
            for row in product(range(-2,3),repeat=n):
                for rhs in range(-4,5):
                    p=problem(row,rhs)
                    for three in (False,True):
                        direct=ilp_to_cnf(p,width_three=three)
                        reference=ilp_to_cnf(p,width_three=three,encoding='arithmetic')
                        self.audit(direct,complete=direct.target.nvars<=9)
                        self.audit(reference)
                        for field in ('n','m','L','witness_bits','variable_id_bits'):
                            self.assertLessEqual(direct.target.parameters[field],reference.target.parameters[field])
                        if three:self.assertLessEqual(direct.target.parameters['k'],reference.target.parameters['k'])

    def test_cnf_ilp_roundtrip_raw_occurrences_and_all_eight_clause_subsets(self):
        fixtures=[CNF(0,()),CNF(0,((),)),CNF(7,()),CNF(5,((1,1,-2),(1,-1),(3,3),(3,3))),
                  CNF(6,((1,2,3,4,5),(-1,-2,-3,-4,-5)))]
        for n in range(3):
            literals=tuple(range(1,n+1))+tuple(range(-n,0))
            fixtures += [CNF(n,(c,c)) for h in range(5) for c in product(literals,repeat=h)]
        full=tuple(product((-1,1),(-2,2),(-3,3)))
        fixtures += [CNF(4,tuple(c for i,c in enumerate(full) if mask>>i&1)) for mask in range(256)]
        for p in fixtures:
            normalized=tuple(tuple(sorted(set(c),key=lambda lit:abs(lit))) for c in p.clauses if all(-lit not in c for lit in c))
            linear=cnf_to_ilp(p).target
            direct=ilp_to_cnf(linear)
            expected=CNF(0,((),)) if () in normalized else CNF(p.nvars,normalized)
            self.assertEqual(direct.target,expected)
            for three in (False,True):
                r=ilp_to_cnf(linear,width_three=three)
                self.audit(r,complete=r.target.nvars<=12)
                self.assertEqual(count(r.target),sum(p.accepts(w) for w in words(p.nvars)))

    def test_mixed_layouts_seeded_rows_and_retained_free_coordinates(self):
        rng=random.Random(20261105)
        samples=[BinaryILP(5,((-1,-1,-1,-1,0),(1,1,1,0,0),(0,0,0,0,0)),(-1,1,0)),
                 problem((100,1,0),1),problem((1<<127,1,0),1)]
        for _ in range(60):
            n=rng.randrange(6);m=rng.randrange(5)
            matrix=tuple(tuple(rng.randrange(-4,5) for _ in range(n)) for _ in range(m))
            rhs=tuple(rng.randrange(-6,7) for _ in range(m))
            samples.append(BinaryILP(n,matrix,rhs,4,4))
        for p in samples:
            for three in (False,True):
                direct=ilp_to_cnf(p,width_three=three)
                reference=ilp_to_cnf(p,width_three=three,encoding='arithmetic')
                self.audit(direct,complete=direct.target.nvars<=12);self.audit(reference)
                for field in ('n','m','L'):self.assertLessEqual(direct.target.parameters[field],reference.target.parameters[field])
        free=ilp_to_cnf(BinaryILP(8,(),()))
        self.assertEqual(free.target,CNF(8,()))
        self.assertEqual(count(free.target),256)

    def test_constructor_avoids_search_and_clausal_arithmetic_and_retains_width_tradeoff(self):
        p=problem((-1,)*7,-1)
        with patch('np.circuits.CircuitCNF.add_words',side_effect=AssertionError('arithmetic allocated')):
            for three in (False,True):
                r=ilp_to_cnf(p,width_three=three)
                self.audit(r,complete=True)
        raw=ilp_to_cnf(p).target;old=ilp_to_cnf(p,encoding='arithmetic').target
        prefix=ilp_to_cnf(p,width_three=True,target_id='sat')
        self.assertEqual(prefix.target_id,'sat')
        self.assertEqual(prefix.target,ilp_to_cnf(p,width_three=True).target)
        self.audit(prefix,complete=True)
        self.assertGreater(raw.parameters['k'],old.parameters['k'])
        for field in ('n','m','L'):self.assertLess(raw.parameters[field],old.parameters[field])
        for field in ('n','m','L','k'):self.assertLessEqual(prefix.target.parameters[field],old.parameters[field])
        with (patch('np.classic.ilp_models',side_effect=AssertionError('source search')),
              patch('np.solvers.models',side_effect=AssertionError('target search'))):
            r=ilp_to_cnf(p)
            self.assertEqual(r.target,CNF(7,(tuple(range(1,8)),)))

    def test_options_types_and_portable_boundary_cases(self):
        for row,rhs in (((True,),0),((1,),False),((1.0,),0)):
            with self.assertRaises(ValueError):classify_row(row,rhs)
        p=problem((1,),0)
        for value in (None,True,1,'unknown'):
            with self.assertRaises(ValueError):ilp_to_cnf(p,encoding=value)
        for value in (None,1,'yes'):
            with self.assertRaises(ValueError):ilp_to_cnf(p,width_three=value)
        for value in (True,1,'unknown','3sat'):
            with self.assertRaises(ValueError):ilp_to_cnf(p,target_id=value)
        from np.testing.fixtures import cases
        selected=[case for case in cases().values() if 'weighted-row' in case.categories]
        self.assertEqual(len(selected),15)
        for case in selected:
            for three in (False,True):
                r=ilp_to_cnf(case.instance,width_three=three)
                self.audit(r,complete=r.target.nvars<=12)
                self.assertEqual(count(r.target),case.expected_count)


if __name__=='__main__':unittest.main()
