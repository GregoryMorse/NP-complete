"""Independent finite counts, full inverse maps and source-shape accounting."""
import copy
import itertools as it
import random
import unittest

from np.classic import *
from np.formulas import evaluate_formula,formula_spec,predict_parameters
from np.registry import registry,build_reduction,expansion_gate
from np.routing import build_path,build_route,route_registry,route_coverage,approved_fallback
from np.oracles import brute_models
from np.solvers import models
from np.graphs import cycles,brute_cycles
from np.tsp import TSP,tours,brute_tours
from np.verify import audit_witnesses


def classic_examples():
    from np.set_cover import BoundedSetSystem
    return {'binary-ilp':BinaryILP(2,((1,-1),),(0,)),
            **{kind:VertexSubset(Graph(2,((0,1),),False),1,kind) for kind in KINDS},
            'exact-cover':ExactCover(2,((0,),(1,),(0,1),())),
            **{kind:BoundedSetSystem(2,((0,),(1,),(0,1),()),2,kind) for kind in ('set-cover','hitting-set')}}


def witnesses(p,*,oracle=False):
    from np.lab import models,oracle_models
    return oracle_models(p) if oracle else models(p)


class ClassicTests(unittest.TestCase):
    def audit(self,r):
        return audit_witnesses(r,witnesses(r.source,oracle=True),witnesses(r.target))

    def test_all_signed_two_variable_single_rows_and_random_interactions(self):
        for n in range(3):
            for row in it.product(range(-2,3),repeat=n):
                for rhs in range(-4,5):
                    p=BinaryILP(n,(row,),(rhs,),3,4)
                    self.assertEqual(set(ilp_models(p)),set(brute_witnesses(p)))
                    for three in (False,True):self.audit(ilp_to_cnf(p,width_three=three))
        rng=random.Random(20261027)
        for _ in range(80):
            n=rng.randrange(6);m=rng.randrange(5)
            p=BinaryILP(n,tuple(tuple(rng.randrange(-4,5) for i in range(n)) for j in range(m)),
                        tuple(rng.randrange(-8,9) for j in range(m)),4,5)
            self.assertEqual(set(ilp_models(p)),set(brute_witnesses(p)))
            self.audit(ilp_to_cnf(p))
        huge=BinaryILP(2,((2**127,-2**126),),(2**125,),129,127)
        self.audit(ilp_to_cnf(huge))

    def test_cnf_ilp_raw_literals_and_clause_boundaries(self):
        for n in range(3):
            literals=tuple(range(1,n+1))+tuple(range(-n,0))
            for width in range(4):
                for clause in it.product(literals,repeat=width):
                    self.audit(cnf_to_ilp(CNF(n,(clause,clause))))
        for p in (CNF(0,()),CNF(0,((),)),CNF(4,()),CNF(3,tuple(it.product((-1,1),(-2,2),(-3,3))))):
            self.audit(cnf_to_ilp(p))

    def test_all_small_graphs_thresholds_native_and_all_subset_directions(self):
        for n in range(5):
            pairs=tuple(combinations(range(n),2))
            for mask in range(1<<len(pairs)):
                graph=Graph(n,tuple(e for i,e in enumerate(pairs) if mask & (1<<i)),False)
                for kind in KINDS:
                    for threshold in range(-1,n+2):
                        p=VertexSubset(graph,threshold,kind)
                        self.assertEqual(set(subset_models(p)),set(brute_witnesses(p)))
                        self.audit(subset_to_ilp(p))
                        self.audit(subset_to_cnf(p))
                        for target in KINDS:
                            if target!=kind:self.audit(subset_duality(p,target_id=target))

    def test_sat_local_tuple_gadgets_all_clause_subsets_through_two_variables(self):
        for n in range(3):
            clauses=[]
            for selected in it.product((0,1,-1),repeat=n):
                clauses.append(tuple(s*(i+1) for i,s in enumerate(selected) if s))
            for mask in range(1<<len(clauses)):
                p=CNF(n,tuple(c for j,c in enumerate(clauses) if mask & (1<<j)))
                self.audit(threecnf_to_independent_set(p));self.audit(threecnf_to_exact_cover(p))
        full=tuple(it.product((-1,1),(-2,2),(-3,3)))
        for mask in range(256):
            p=CNF(3,tuple(c for j,c in enumerate(full) if mask & (1<<j)))
            self.audit(threecnf_to_independent_set(p));self.audit(threecnf_to_exact_cover(p))
        for p in (CNF(0,()),CNF(3,()),CNF(3,((1,1,-1),(2,2),(2,2))),CNF(3,((),(1,2,3)))):
            self.audit(threecnf_to_independent_set(p));self.audit(threecnf_to_exact_cover(p))

    def test_indexed_exact_cover_exhaustive_small_systems_and_all_encodings(self):
        for u in range(3):
            rows=tuple(tuple(i for i in range(u) if mask & (1<<i)) for mask in range(1<<u))
            for t in range(5):
                for selected in it.product(rows,repeat=t):
                    p=ExactCover(u,selected)
                    self.assertEqual(set(exact_cover_models(p)),set(brute_witnesses(p)))
                    self.audit(exact_cover_to_ilp(p))
                    for three in (False,True):
                        for encoding in ('auto','direct','counter'):self.audit(exact_cover_to_cnf(p,width_three=three,encoding=encoding))
        for d in range(11):
            for three in (False,True):
                for encoding in ('auto','direct','counter'):
                    self.audit(exact_cover_to_cnf(ExactCover(1,((0,),)*d+((),)),width_three=three,encoding=encoding))

    def test_binary_universe_exact_cover_omission(self):
        u=(1<<512)-1
        p=ExactCover(u,((0,u-1),(u-1,u-1),()))
        self.assertEqual(p.parameters['element_id_bits'],512)
        self.assertEqual(p.parameters['f_max'],2)
        self.assertFalse(any(p.accepts(w) for w in it.product((False,True),repeat=3)))
        keys=['X03']+[f'X02-{target}{suffix}' for target in ('sat','3sat')
                      for suffix in ('','-direct','-counter')]
        for key in keys:
            r=build_reduction(key,p)
            expected=BinaryILP(0,((),),(-1,),1,1) if key=='X03' else CNF(0,((),))
            self.assertEqual(r.target,expected)
            self.audit(r)
            with self.assertRaises(ValueError):
                r.encode((False,False,False))
            with self.assertRaises(ValueError):
                r.decode(())

    def test_every_registered_classic_variant_formulas_and_contract(self):
        examples=classic_examples();examples.update(sat=CNF(3,((1,2,3),)),**{'3sat':CNF(3,((1,2,3),))})
        for entry in registry()['implementations']:
            if not entry.get('classic_family'):continue
            r=build_reduction(entry['id'],examples[entry['source']]);self.audit(r)
            self.assertEqual(r.target.parameters,evaluate_formula(formula_spec(entry),entry,r.source))
        entry=next(r for r in registry()['implementations'] if r['id']=='X01')
        spec=copy.deepcopy(formula_spec(entry));spec['cases'][0]['destination']['I']='I+1'
        self.assertNotEqual(evaluate_formula(spec,entry,examples['3sat']),predict_parameters(entry,examples['3sat']))

    def test_all_100_cells_boundary_counts_and_inverse_maps(self):
        coverage=route_coverage(10)
        self.assertEqual((coverage['parsimony_covered_cells'],coverage['direct_cells'],coverage['composed_fallback_cells'],coverage['generic_identity_cells']),(100,43,51,6))
        for true in (False,True):
            fixtures={'sat':CNF(0,() if true else ((),)),'3sat':CNF(0,() if true else ((),)),
                      'binary-ilp':BinaryILP(0,() if true else ((),),() if true else (-1,)),
                      'exact-cover':ExactCover(0 if true else 1,()),
                      'directed-hamiltonian-cycle':Graph(0,()),'undirected-hamiltonian-cycle':Graph(0,(),False),
                      'tsp':TSP((),0,1,1)}
            fixtures.update({kind:VertexSubset(Graph(0,(),False),0 if true else (-1 if kind=='vertex-cover' else 1),kind) for kind in KINDS})
            for cell in coverage['cells']:
                source=fixtures[cell['source']]
                if cell['status']=='direct':r=build_reduction(cell['direct_variants'][0],source)
                elif cell['status']=='identity':r=build_path(cell['source'],[],source)
                else:r=build_route(cell['composed_fallbacks'][0],source)
                self.audit(r)
        for record in route_registry()['routes']:
            if not record.get('parameter_program'):continue
            changed=copy.deepcopy(record);changed['parameter_program'][0]['formula']['cases'][0]['destination'].update(n='999')
            self.assertFalse(approved_fallback(changed,registry()))

    def test_input_validation_and_rejected_witnesses(self):
        for args in ((1,((2,),),(0,),2,2),(1,((1,),),(2,),2,2),(1,((True,),),(0,),2,2),(True,(),(),2,2)):
            with self.assertRaises(ValueError):BinaryILP(*args)
        with self.assertRaises(ValueError):VertexSubset(Graph(1,()),0,'clique')
        with self.assertRaises(ValueError):ExactCover(1,((2,),))
        with self.assertRaises(ValueError):ExactCover(2,((1,True),))
        with self.assertRaises(ValueError):threecnf_to_exact_cover(CNF(4,((1,2,3,4),)))
        for p in classic_examples().values():
            self.assertFalse(p.accepts((1,)*p.parameters['witness_bits']))

    def test_cached_counts_free_choices_and_solver_agreement(self):
        rng=random.Random(123)
        for _ in range(100):
            n=rng.randrange(7);edges=tuple(e for e in combinations(range(n),2) if rng.randrange(2))
            problems=[VertexSubset(Graph(n,edges,False),rng.randrange(-1,n+2),kind) for kind in KINDS]
            problems.append(BinaryILP(n,(tuple(rng.randrange(-3,4) for i in range(n)),),(rng.randrange(-5,6),),3,4))
            problems.append(ExactCover(3,tuple(tuple(i for i in range(3) if rng.randrange(2)) for j in range(n))))
            for p in problems:
                expected=set(brute_witnesses(p));self.assertEqual(count(p),len(expected))
                answer=solve(p);self.assertEqual(answer is not None,bool(expected))
                if answer is not None:self.assertIn(answer,expected)
        self.assertEqual(count(BinaryILP(100,(),())),1<<100)
        self.assertEqual(count(ExactCover(0,((),)*100)),1<<100)
        self.assertEqual(count(VertexSubset(Graph(100,(),False),0,'independent-set')),1<<100)

    def test_canonical_seven_element_exact_cover(self):
        # Standard Algorithm X example, relabeled to zero-based elements.
        rows=((0,3,6),(0,3),(3,4,6),(2,4,5),(1,2,5,6),(1,6))
        p=ExactCover(7,rows)
        expected=(False,True,False,True,False,True)
        self.assertEqual(list(exact_cover_models(p)),[expected]);self.assertEqual(count(p),1)
        self.assertEqual(count(ExactCover(7,rows+((),))),2)
        self.assertEqual(count(ExactCover(7,rows+(rows[1],))),2)
        self.audit(exact_cover_to_cnf(p));self.audit(exact_cover_to_ilp(p))


if __name__=='__main__':unittest.main()
