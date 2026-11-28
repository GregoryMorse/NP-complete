"""Independent semantics and adversarial tests for shared gadget proofs."""
import copy
import itertools
import json
import unittest
from collections import Counter
from dataclasses import replace
from pathlib import Path
from np.optimality.relations import BooleanSpec,make_spec,load_spec
from np.optimality.spec import clause_universe,fibers,semantic_catalog,valid
from np.optimality.exact import certify,certify_exclusion,digest,search,verify_certificate
from np.optimality.representation import representation_search,certify_unrepresentable
from np.optimality.cover import cover_search
from np.optimality.sharing import derive_contract,derive_infeasibility,lift_reference,relabel_boundary,symmetry_obstruction
from np.optimality.bounds import support_minimum,specialize_minimum,count_cube_minimum
from np.optimality.columns import canonical_matrix,certify_column_minimum
from np.families.boolean_gadgets import exact_one_or,exact_one_or_values,nae_or

ROOT=Path(__file__).resolve().parents[1]


def oracle(spec,rows):
    counts=[0]*(1<<spec.boundary)
    for w in itertools.product((False,True),repeat=spec.nvars):
        mode=getattr(spec,'reference_mode','none');family=getattr(spec,'family','cnf')
        if mode=='anchored' and w[spec.boundary]:
            continue
        good=True
        for row in rows:
            values=[w[abs(x)-1] if x>0 else not w[abs(x)-1] for x in row]
            good &= (any(values) if family=='cnf' else
                     sum(values)==1 if family=='exact-one' else sum(values) in (1,2))
        if good:
            reference=mode!='none' and w[spec.boundary]
            x=sum(int(w[i] != reference)<<i for i in range(spec.boundary))
            counts[x]+=1
    return tuple(counts)


def brute_minimum(spec,bound):
    choices=tuple(c for c,_ in semantic_catalog(spec))
    for m in range(bound+1):
        for rows in itertools.combinations(choices,m):
            if valid(spec,oracle(spec,rows)):
                return m
    return None


class BooleanOptimalityFamilyTests(unittest.TestCase):
    def test_or4_uniform_core_two_with_every_possible_extra_clause(self):
        spec=make_spec('or4',auxiliary=4,contract='decision')
        core=((1,2,5),(3,4,-5))
        worlds=[]
        for w in itertools.product((False,True),repeat=8):
            if all(any(w[abs(x)-1]==(x>0) for x in row) for row in core):
                worlds.append((w,sum(int(w[i])<<i for i in range(4))))
        tested=0
        # Three new helpers cover every possible third clause; further unused
        # bits multiply all fibers equally and cannot repair nonuniformity.
        for row in clause_universe(spec):
            counts=[0]*16
            for w,x in worlds:
                if any(w[abs(lit)-1]==(lit>0) for lit in row):
                    counts[x]+=1
            if all(counts[1:]):
                tested+=1
                self.assertGreater(len(set(counts[1:])),1)
        self.assertGreater(tested,100)

    def test_or4_minimal_unsat_core_three_and_four_classification(self):
        helper=BooleanSpec(2,0,2,(True,)*4,family='cnf')
        library=tuple(clause_universe(helper))
        sat=lambda rows:any(all(any(w[abs(x)-1]==(x>0) for x in row) for row in rows)
                            for w in itertools.product((False,True),repeat=2))
        checked=0;four=0
        target=make_spec('or4',auxiliary=2,contract='decision')
        for m in (3,4):
            for core in itertools.combinations(library,m):
                if sat(core) or not all(sat(core[:i]+core[i+1:]) for i in range(m)):
                    continue
                if m==4:
                    four+=1
                    self.assertEqual(sum(map(len,core)),8)
                    self.assertTrue(all(len(row)==2 for row in core))
                    continue
                self.assertIn(sum(map(len,core)),(4,5))
                options=[tuple(s for k in range(4-len(row)) for s in itertools.combinations(range(1,5),k)) for row in core]
                for boundary in itertools.product(*options):
                    if set().union(*map(set,boundary))!={1,2,3,4}:
                        continue
                    rows=tuple(tuple(port)+tuple((abs(lit)+4)*(1 if lit>0 else -1) for lit in row)
                               for port,row in zip(boundary,core))
                    counts=oracle(target,rows)
                    self.assertTrue(valid(target,counts))
                    self.assertGreater(len(set(counts[1:])),1)
                    checked+=1
        self.assertGreater(checked,100)
        self.assertEqual(four,1)

    def test_signed_terminal_forcing_reduces_anchors_but_changes_positive_cost(self):
        from np import CNF
        from np.transforms.boolean import sat_to_exact_one,exact_one_positive
        from np.families.boolean import TripleFormula
        source=CNF(3,((1,),(2,),(3,)))
        old=sat_to_exact_one(source).target
        signed=TripleFormula(3,tuple((x,-x,-x) for x in (1,2,3)))
        old_positive=exact_one_positive(old).target
        new_positive=exact_one_positive(signed).target
        self.assertEqual((old.nvars,len(old.clauses)),(5,4))
        self.assertEqual((signed.nvars,len(signed.clauses)),(3,3))
        self.assertEqual((old_positive.nvars,len(old_positive.clauses)),(5,4))
        self.assertEqual((new_positive.nvars,len(new_positive.clauses)),(8,7))
        for p in (old,signed,old_positive,new_positive):
            self.assertEqual(sum(p.accepts(w) for w in itertools.product((False,True),repeat=p.nvars)),1)

    def test_xor_port_symmetry_reduces_negative_wires_without_another_search(self):
        from np.families.boolean import TripleFormula
        from np.transforms.boolean import exact_one_positive
        spec=make_spec('xor-gate',family='exact-one',auxiliary=3,contract='decision')
        rows=((-1,4,5),(-2,4,6),(-3,5,6))
        base=certify(spec,rows,method='witness_cover',prove_literals=True)
        moved=relabel_boundary(base,(0,1,2),3)
        self.assertEqual(load_spec(moved['specification']).relation,spec.relation)
        self.assertEqual(sum(moved['fiber_counts']),4)
        old=exact_one_positive(TripleFormula(6,rows)).target
        new=exact_one_positive(TripleFormula(6,tuple(map(tuple,moved['clauses'])))).target
        self.assertEqual((old.nvars,len(old.clauses)),(11,7))
        self.assertEqual((new.nvars,len(new.clauses)),(9,5))
        for p in (old,new):
            self.assertEqual(sum(p.accepts(w) for w in itertools.product((False,True),repeat=p.nvars)),4)

    def test_canonical_witness_columns_close_arbitrary_helper_counts(self):
        spec=make_spec('xor-gate',family='nae',auxiliary=3,reference_mode='anchored',contract='decision')
        rows=((-1,2,5),(-1,2,-6),(-1,-3,-6),(-1,-4,-6),
              (-2,3,6),(-2,4,6),(-3,-4,-5),(-3,-4,-6))
        canonical,selected,matrix=canonical_matrix(spec)
        self.assertEqual(canonical.auxiliary,5)
        self.assertEqual(matrix['missing_column_pairs'],(1,2,4,7))
        self.assertEqual(selected.bit_count(),4)
        proof=certify_column_minimum(spec,rows)
        self.assertTrue(verify_certificate(proof)['unbounded_auxiliary_minimum_constraints'])
        self.assertLess(proof['lower_bound']['nodes'],3000)
        fake=copy.deepcopy(proof);fake['canonical_witnesses']^=1
        with self.assertRaises(ValueError):
            verify_certificate(fake)
        with self.assertRaises(ValueError):
            canonical_matrix(replace(spec,reference_mode='free'))
        with self.assertRaises(ValueError):
            canonical_matrix(make_spec('or4',contract='decision'))

    def test_fixed_witness_cover_is_not_silently_a_full_template_exclusion(self):
        spec=make_spec('or-gate',family='nae',auxiliary=1,reference_mode='anchored',contract='decision')
        # Exactly one representative from each positive fiber is mandatory.
        for bad in (0,-1,1<<100):
            with self.assertRaises(ValueError):
                cover_search(spec,3,fixed_witnesses=bad)

    def test_every_signed_triple_and_reference_domain_against_tuple_oracle(self):
        for family in ('cnf','exact-one','nae'):
            for mode in ('none','anchored','free'):
                spec=BooleanSpec(2,1,3,(True,)*4,'decision',1,family,mode)
                for row in clause_universe(spec):
                    self.assertEqual(fibers(spec,(row,)),oracle(spec,(row,)),(family,mode,row))
                self.assertEqual(spec.resources()['assignment_rows'],2**(spec.nvars-(mode=='anchored')))

    def test_semantic_deduplication_preserves_full_library_and_cost(self):
        for family in ('cnf','exact-one','nae'):
            spec=BooleanSpec(2,1,3,(True,)*4,'decision',1,family,'anchored')
            representatives={oracle(spec,(row,)):row for row,_ in semantic_catalog(spec)}
            full=oracle(spec,())
            for row in clause_universe(spec):
                counts=oracle(spec,(row,))
                if counts!=full:
                    self.assertIn(counts,representatives)
                    self.assertLessEqual(len(representatives[counts]),len(row))

    def test_cover_and_representability_match_complete_small_libraries(self):
        for family in ('cnf','exact-one','nae'):
            for truth in itertools.product((False,True),repeat=2):
                for contract,factor in (('decision',1),('exact',1),('uniform',2)):
                    spec=BooleanSpec(1,1,3,truth,contract,factor,family)
                    library_size=len(semantic_catalog(spec))
                    expected=brute_minimum(spec,library_size)
                    representation=representation_search(spec)
                    self.assertEqual(representation['status']=='representable',expected is not None,spec)
                    for bound in range(4):
                        got=cover_search(spec,bound)
                        self.assertNotEqual(got['status'],'incomplete')
                        self.assertEqual(got['status']=='feasible_within_bound',
                                         expected is not None and expected<=bound,spec)
                        if 'clauses' in got:
                            self.assertTrue(valid(spec,oracle(spec,got['clauses'])))

    def test_cover_literal_budgets_against_exhaustive_subset_search(self):
        for truth in itertools.product((False,True),repeat=4):
            spec=BooleanSpec(2,0,2,truth,family='cnf')
            for m in range(4):
                for L in range(2*m+1):
                    naive=search(spec,m,max_literals=L)
                    covered=cover_search(spec,m,max_literals=L)
                    self.assertEqual(naive['status']=='minimum_found',covered['status']=='feasible_within_bound')

    def test_existing_or_and_new_xor_kernels_have_minimum_helpers_and_constraints(self):
        xor_rows=((-1,4,5),(-2,4,6),(-3,5,6))
        for name,rows in (('or-gate',exact_one_or(1,2,3,4,5,6)),('xor-gate',xor_rows)):
            for h in range(3):
                spec=make_spec(name,family='exact-one',auxiliary=h,contract='decision')
                proof=certify_unrepresentable(spec)
                self.assertTrue(verify_certificate(proof)['independently_proven'])
                exact=derive_infeasibility(proof,'exact')
                self.assertNotIn('clauses',verify_certificate(exact))
            spec=make_spec(name,family='exact-one',auxiliary=3,contract='decision')
            proof=certify(spec,rows,method='witness_cover',prove_literals=True)
            whole=support_minimum(proof)
            self.assertTrue(verify_certificate(whole)['unbounded_auxiliary_minimum_constraints'])
            exact=derive_contract(whole,'exact')
            self.assertEqual(sum(exact['fiber_counts']),4)
            padded=replace(spec,auxiliary=4,contract='uniform',factor=2)
            divided=specialize_minimum(whole,padded)
            self.assertEqual(sum(verify_certificate(divided)['fiber_counts']),8)
        for a,b in itertools.product((False,True),repeat=2):
            z,u,v,w=exact_one_or_values(a,b)
            self.assertEqual(oracle(make_spec('or-gate',family='exact-one',auxiliary=3),
                                    exact_one_or(1,2,3,4,5,6)),(1,0,0,0,0,1,1,1))
            self.assertEqual(z,a or b)

    def test_nae_reference_pairing_for_every_small_formula(self):
        anchored=BooleanSpec(2,2,3,(True,)*4,'decision',1,'nae','anchored')
        raw=replace(anchored,reference_mode='free')
        library=tuple(c for c,_ in semantic_catalog(anchored))
        for m in range(4):
            for rows in itertools.combinations(library,m):
                a=oracle(anchored,rows);r=oracle(raw,rows)
                self.assertEqual(r,tuple(2*x for x in a))

    def test_one_nae_or_physical_gadget_has_three_checked_contract_views(self):
        spec=make_spec('or-gate',family='nae',auxiliary=1,reference_mode='anchored',contract='decision')
        rows=nae_or(1,2,3,4)
        decision=certify(spec,rows,method='witness_cover',prove_literals=True)
        exact=derive_contract(decision,'exact')
        divided=lift_reference(exact)
        raw_decision=derive_contract(divided,'decision')
        self.assertEqual(sum(exact['fiber_counts']),4)
        self.assertEqual(sum(divided['fiber_counts']),8)
        self.assertEqual(divided['clauses'],exact['clauses'])
        self.assertEqual(verify_certificate(raw_decision)['fiber_counts'],(2,0,0,0,0,2,2,2))
        # Raw primary values alone are sometimes outside the source relation.
        self.assertFalse(spec.relation[2])
        self.assertTrue(spec.relation[2 ^ 7])

    def test_a_shared_reference_contributes_one_global_factor(self):
        truth=tuple(bool(x&(1<<3))==bool(x&1 or x&2)
                    and bool(x&(1<<4))==bool(x&(1<<3) or x&4) for x in range(32))
        anchored=BooleanSpec(5,1,3,truth,'exact',1,'nae','anchored')
        rows=nae_or(1,2,4,6)+nae_or(4,3,5,6)
        raw=replace(anchored,reference_mode='free',contract='uniform',factor=2)
        a=oracle(anchored,rows);r=oracle(raw,rows)
        self.assertEqual(sum(a),8)
        self.assertEqual(sum(r),16)
        self.assertEqual(r,tuple(2*v for v in a))
        self.assertTrue(valid(raw,r))

    def test_portfolio_profiles_have_positive_fibers_and_exact_comparators(self):
        data=json.loads((ROOT/'results/optimality/boolean/index.json').read_text())
        records={r['id']:r for r in data['profiles']}
        self.assertEqual(len(records),len(data['profiles']))
        self.assertGreaterEqual(len(records),174)
        self.assertGreater(data['reused_proofs'],100)
        self.assertEqual(dict(Counter(r['status'] for r in records.values())),data['status_counts'])
        self.assertFalse(data['whole_square_globally_optimal'])
        strict=0
        for record in records.values():
            saved=json.loads((ROOT/record['path']).read_text())['certificate']
            self.assertTrue(saved['independently_proven'])
            if record['status']!='minimum':
                self.assertNotIn('clauses',saved)
                continue
            spec=load_spec(saved['specification'])
            self.assertEqual(list(spec.relation),record['source_relation'])
            self.assertEqual(spec.relation,make_spec(record['source']).relation)
            counts=oracle(spec,saved['clauses'])
            self.assertTrue(valid(spec,counts))
            self.assertEqual(list(counts),saved['fiber_counts'])
            self.assertGreater(record['source_count'],0)
            self.assertEqual(sum(counts),record['target_count'])
            if getattr(spec,'family','cnf')=='exact-one':
                from np.families.boolean import TripleFormula
                from np.transforms.boolean import exact_one_positive
                positive=exact_one_positive(TripleFormula(spec.nvars,tuple(map(tuple,saved['clauses'])))).target
                self.assertEqual((positive.nvars,len(positive.clauses)),
                                 (record['positive_image']['variables'],record['positive_image']['clauses']))
            if record['strict_count_increase']:
                strict+=1
                other=records[record['same_source_exact_comparator']]
                self.assertEqual(other['contract'],'exact')
                self.assertEqual(other['source_relation'],record['source_relation'])
                self.assertEqual(other['target_count'],record['source_count'])
                self.assertGreater(record['target_count'],other['target_count'])
        self.assertGreaterEqual(strict,37)

    def test_portfolio_frontiers_drop_division_when_exact_is_no_larger(self):
        data=json.loads((ROOT/'results/optimality/boolean/index.json').read_text())
        groups=data['known_frontiers']
        exactone_division=next(g for g in groups if g['source']=='or-gate'
            and g['family']=='exact-one' and g['track']=='division')
        self.assertTrue(exactone_division['profiles'])
        self.assertFalse(exactone_division['recommended_profiles'])
        raw_nae=next(g for g in groups if g['source']=='or-gate' and g['family']=='nae'
                     and not g['anchored_target'] and g['track']=='division')
        self.assertEqual(raw_nae['recommended_profiles'],['or/nae/h1/raw-uniform-2'])
        source_points={r['id']:r for r in data['profiles']}
        a=source_points['or/nae/h1/anchored-exact']
        b=source_points['or/nae/h1/raw-uniform-2']
        self.assertEqual(a['physical_gadget_sha256'],b['physical_gadget_sha256'])
        self.assertEqual((a['target_count'],b['target_count']),(4,8))

    def test_xor_nae_cover_proves_eight_constraints_and_exact_count(self):
        spec=make_spec('xor-gate',family='nae',auxiliary=3,reference_mode='anchored',contract='decision')
        for h in (1,2):
            self.assertEqual(representation_search(replace(spec,auxiliary=h))['status'],'infeasible_entire_template')
        rows=((-1,2,5),(-1,2,-6),(-1,-3,-6),(-1,-4,-6),
              (-2,3,6),(-2,4,6),(-3,-4,-5),(-3,-4,-6))
        proof=certify(spec,rows,method='witness_cover',prove_literals=True)
        self.assertTrue(proof['independently_proven'])
        self.assertLess(proof['lower_bound']['nodes'],1000)
        self.assertEqual(oracle(spec,rows),(1,0,0,1,0,1,1,0))
        raw=lift_reference(derive_contract(proof,'exact'))
        self.assertEqual(sum(verify_certificate(raw)['fiber_counts']),8)

    def test_nae_symmetry_obstructions_and_vacuous_false_relation(self):
        for h in range(4):
            spec=make_spec('or-gate',family='nae',auxiliary=h,contract='decision')
            self.assertEqual(verify_certificate(symmetry_obstruction(spec))['rule'],'boundary_complement_closure')
        for h in (1,2,3):
            spec=make_spec('or-gate',family='nae',auxiliary=h,reference_mode='free')
            self.assertEqual(verify_certificate(symmetry_obstruction(spec))['rule'],'even_normalized_fibers')
        bad=BooleanSpec(1,1,3,(False,False),'exact',1,'nae','free')
        with self.assertRaises(ValueError):
            symmetry_obstruction(bad)
        with self.assertRaises(ValueError):
            symmetry_obstruction(make_spec('or-gate',family='exact-one'))

    def test_signed_port_substitution_shares_or_and_and_proofs(self):
        spec=make_spec('or-gate',family='nae',auxiliary=1,reference_mode='anchored',contract='decision')
        proof=certify(spec,nae_or(1,2,3,4),prove_literals=True)
        for permutation in itertools.permutations(range(3)):
            for flips in range(8):
                moved=relabel_boundary(proof,permutation,flips)
                checked=verify_certificate(moved)
                self.assertTrue(valid(load_spec(checked['specification']),oracle(load_spec(checked['specification']),checked['clauses'])))
        and_proof=relabel_boundary(proof,(0,1,2),7)
        self.assertEqual(load_spec(and_proof['specification']).relation,make_spec('and-gate').relation)

    def test_count_cube_bound_closes_or4_over_every_helper_count(self):
        upper=json.loads((ROOT/'results/optimality/or4_exact.json').read_text())['certificate']
        source=load_spec(upper['specification'])
        exclusions=[certify_exclusion(replace(source,auxiliary=h),3) for h in range(3)]
        whole=count_cube_minimum(upper,exclusions)
        checked=verify_certificate(whole)
        self.assertEqual(checked['maximum_competing_helpers'],2)
        self.assertEqual(checked['target_model_count'],15)
        fake=copy.deepcopy(whole);fake['target_model_count']=16
        with self.assertRaises(ValueError):
            verify_certificate(fake)
        with self.assertRaises(ValueError):
            count_cube_minimum(upper,exclusions[:2])

    def test_counting_scope_cannot_be_broadened_by_fixed_capacity(self):
        s=make_spec('or3')
        exact=certify(s,((1,2,3),),prove_literals=True)
        whole=count_cube_minimum(exact,[])
        decision=derive_contract(whole,'decision')
        self.assertFalse(decision['unbounded_auxiliary_minimum_constraints'])
        self.assertIsNone(decision['unbounded_lower_contract'])
        with self.assertRaises(ValueError):
            specialize_minimum(whole,replace(s,auxiliary=1,contract='uniform',factor=2))

    def test_forged_scope_factor_and_infeasibility_witnesses_are_rejected(self):
        s=make_spec('or-gate',family='nae',auxiliary=1,reference_mode='anchored',contract='decision')
        p=certify(s,nae_or(1,2,3,4),prove_literals=True)
        fake=copy.deepcopy(p)
        fake.update(unbounded_auxiliary_minimum_constraints=True,unbounded_lower_contract={'kind':'decision'})
        with self.assertRaises(ValueError):
            verify_certificate(fake)
        lifted=lift_reference(derive_contract(p,'exact'))
        fake=copy.deepcopy(lifted);fake['specification']['factor']=1
        fake['specification_sha256']=digest(fake['specification'])
        with self.assertRaises(ValueError):
            verify_certificate(fake)
        impossible=certify_unrepresentable(make_spec('or-gate',family='exact-one',contract='decision'))
        lifted=derive_infeasibility(impossible,'exact');lifted['clauses']=()
        with self.assertRaises(ValueError):
            verify_certificate(lifted)

    def test_full_factor_spectrum_and_search_interruptions(self):
        for q in range(2,9):
            spec=make_spec('or-gate',family='exact-one',auxiliary=3,contract='uniform',factor=q)
            proof=certify_unrepresentable(spec)
            self.assertTrue(verify_certificate(proof)['independently_proven'])
        spec=make_spec('xor-gate',family='nae',auxiliary=3,reference_mode='anchored')
        self.assertEqual(cover_search(spec,7,max_nodes=1)['status'],'incomplete')
        self.assertEqual(representation_search(spec,max_nodes=1)['status'],'incomplete')
        with self.assertRaises(ValueError):
            certify_unrepresentable(spec,max_nodes=1)
        for args in ({'reference_mode':'anchored'},{'family':'unknown'},
                     {'family':'nae','width':2}):
            with self.assertRaises(ValueError):
                make_spec('or-gate',**args)


if __name__=='__main__':
    unittest.main()
