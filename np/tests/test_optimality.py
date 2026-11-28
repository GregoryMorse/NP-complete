"""Independent small-universe cross-checks and adversarial proof tests."""
import copy
import itertools
import json
import subprocess
import sys
import unittest
from pathlib import Path
from np import CNF, cnf_to_3cnf
from np.optimality.spec import CNFSpec, clause_universe, fibers, named_spec, valid
from np.optimality.exact import certify, certify_infeasible, digest, search, verify_certificate

ROOT = Path(__file__).resolve().parents[1]


def naive(spec, bound):
    """No bitset pruning or optimized checker routines: full tuple evaluation."""
    choices = tuple(clause_universe(spec))
    for m in range(bound + 1):
        for clauses in itertools.combinations(choices, m):
            counts = []
            for boundary in itertools.product((False, True), repeat=spec.boundary):
                count = 0
                for auxiliary in itertools.product((False, True), repeat=spec.auxiliary):
                    w = boundary + auxiliary
                    count += all(any(w[abs(lit)-1] == (lit > 0) for lit in row) for row in clauses)
                # Convert tuple-product (MSB-first) boundary order explicitly.
                x = sum(int(b) << i for i, b in enumerate(boundary))
                counts.append((x, count))
            ordered = tuple(c for _, c in sorted(counts))
            if all((c > 0 if spec.contract == 'decision' else c == spec.factor)
                   if wanted else c == 0 for wanted, c in zip(spec.relation, ordered)):
                return m
    return None


class OptimalityTests(unittest.TestCase):
    def test_forged_infeasibility_and_literal_lower_bounds_are_rejected(self):
        proof = certify_infeasible(named_spec('or4',0))
        self.assertTrue(verify_certificate(proof)['independently_proven'])
        fake = copy.deepcopy(proof)
        fake['specification']['width'] = 4
        fake['specification_sha256'] = digest(fake['specification'])
        with self.assertRaises(ValueError):
            verify_certificate(fake)
        # Weaken one binary clause without changing its Boolean function.
        nonminimal = ((1,2,-5),(-1,2,5),(-2,5),(3,4,5))
        proof = certify(named_spec('or4',1), nonminimal, prove_literals=True)
        self.assertTrue(proof['independently_proven'])
        self.assertFalse(proof['literal_optimal_at_minimum_clauses'])
        proof['literal_optimal_at_minimum_clauses'] = True
        with self.assertRaises(ValueError):
            verify_certificate(proof)

    def test_finite_pareto_frontier_and_partial_search_scope(self):
        from np.optimality.frontier import frontier
        result = frontier(named_spec('or4', 1), 4)
        self.assertTrue(result['complete_within_bounds'])
        self.assertEqual([(p['clauses'],p['literals']) for p in result['points']], [(4,10)])
        interrupted = frontier(named_spec('or4', 1), 4, max_nodes=1)
        self.assertFalse(interrupted['complete_within_bounds'])
        # Compare every point against an independent complete small library.
        for truth in itertools.product((False, True), repeat=4):
            spec = CNFSpec(2,0,2,truth)
            costs = set()
            universe = tuple(clause_universe(spec))
            for m in range(5):
                for rows in itertools.combinations(universe,m):
                    p = CNF(2,rows)
                    if tuple(p.accepts(tuple(bool(x & (1<<i)) for i in range(2))) for x in range(4)) == truth:
                        costs.add((m,sum(map(len,rows))))
            expected = sorted((m,L) for m,L in costs if not any(a<=m and b<=L and (a,b)!=(m,L) for a,b in costs))
            found = frontier(spec,4)
            self.assertTrue(found['complete_within_bounds'])
            self.assertEqual([(p['clauses'],p['literals']) for p in found['points']], expected)

    def test_all_two_port_relations_against_independent_naive_minima(self):
        for truth in itertools.product((False, True), repeat=4):
            for auxiliary, contract, factor in ((0, 'exact', 1), (1, 'decision', 1),
                                                 (1, 'exact', 1), (1, 'uniform', 2)):
                spec = CNFSpec(2, auxiliary, 2, truth, contract, factor)
                expected = naive(spec, 4)
                result = search(spec, 4, seconds=10)
                actual = result.get('minimum_clauses')
                self.assertEqual(actual, expected, spec)
                self.assertNotEqual(result['status'], 'incomplete')

    def test_current_four_clause_reduction_has_a_complete_local_lower_bound(self):
        p = CNF(4, ((1, 2, 3, 4),))
        exact = cnf_to_3cnf(p)
        proof = certify(named_spec('or4', 1), exact.target.clauses, prove_literals=True)
        self.assertTrue(proof['independently_proven'])
        self.assertTrue(proof['literal_optimal_at_minimum_clauses'])
        self.assertEqual(proof['size']['clauses'], 4)
        self.assertEqual(proof['size']['literals'], 10)
        self.assertEqual(search(named_spec('or4', 0), 5)['status'], 'infeasible_entire_template')

    def test_nonparsimonious_minimum_has_strict_increase_and_same_source_exact(self):
        source = CNF(4, ((1, 2, 3, 4),))
        reduction = cnf_to_3cnf(source, parsimonious=False)
        spec = named_spec('or4', 1, contract='decision')
        proof = certify(spec, reduction.target.clauses)
        self.assertTrue(proof['independently_proven'])
        self.assertEqual(proof['size']['clauses'], 2)
        self.assertEqual(sum(proof['fiber_counts']), 24)
        self.assertEqual(sum(fibers(named_spec('or4', 1), cnf_to_3cnf(source).target.clauses)), 15)
        self.assertEqual(set(proof['fiber_counts'][1:]), {1, 2})

    def test_uniform_factor_and_accidental_integer_total_ratio_are_distinct(self):
        spec = named_spec('or3', 1, contract='uniform', factor=2)
        proof = certify(spec, ((1, 2, 3),))
        self.assertTrue(proof['independently_proven'])
        self.assertEqual(proof['fiber_counts'], (0,) + (2,) * 7)
        self.assertEqual(sum(proof['fiber_counts']), 14)
        same_source_exact = fibers(named_spec('or3'), ((1, 2, 3),))
        self.assertEqual(sum(same_source_exact), 7)
        # Six target models / two source models is integer three, but fibers 4,2.
        bad = CNFSpec(2, 2, 2, (False, True, False, True), 'uniform', 3)
        counts = fibers(bad, ((1,), (-2, 3)))
        self.assertEqual(counts, (0, 4, 0, 2))
        self.assertEqual(sum(counts), 3 * sum(bad.relation))
        self.assertFalse(valid(bad, counts))

    def test_incomplete_search_is_never_an_optimality_proof(self):
        spec = named_spec('or4', 1)
        result = search(spec, 4, max_nodes=1)
        self.assertEqual(result['status'], 'incomplete')
        proof = certify(spec, cnf_to_3cnf(CNF(4, ((1,2,3,4),))).target.clauses, max_nodes=1)
        self.assertFalse(proof['independently_proven'])
        with self.assertRaises(ValueError):
            verify_certificate(proof)

    def test_forged_witness_counts_and_scope_are_rejected(self):
        spec = named_spec('or-gate')
        proof = certify(spec, ((1,2,-3), (-1,3), (-2,3)))
        self.assertTrue(verify_certificate(proof)['independently_proven'])
        for field, value in (('fiber_counts', [0]*8), ('global_reduction_optimality', True),
                              ('specification_sha256', '0'*64)):
            changed = copy.deepcopy(proof)
            changed[field] = value
            with self.assertRaises(ValueError):
                verify_certificate(changed)
        changed = copy.deepcopy(proof)
        changed['clauses'] = ((1,),)
        with self.assertRaises(ValueError):
            verify_certificate(changed)

    def test_empty_true_false_declared_free_slots_and_width_boundaries(self):
        for name, expected in (('true', 0), ('false', 1)):
            result = search(named_spec(name), 1)
            self.assertEqual(result['minimum_clauses'], expected)
        true_extra = named_spec('true', 1, width=0)
        self.assertEqual(search(true_extra, 3)['status'], 'infeasible_entire_template')
        uniform = named_spec('true', 1, width=0, contract='uniform', factor=2)
        self.assertEqual(search(uniform, 0)['minimum_clauses'], 0)
        for args in ((13,0,3,()), (1,0,-1,(False,True)), (1,0,1,(0,1)),
                     (1,0,1,(False,True),'uniform',2), (1,1,1,(False,True),'exact',2)):
            with self.assertRaises(ValueError):
                CNFSpec(*args)
        with self.assertRaises(ValueError):
            fibers(named_spec('or3'), ((1,-1),))
        with self.assertRaises(ValueError):
            search(named_spec('or3'), 2, max_literals=-1)

    def test_os_memory_limit_rejects_an_oversized_allocation_in_a_child(self):
        code = "from np.optimality.memory import limit_memory; limit_memory(64)\ntry:\n b=bytearray(128_000_000)\nexcept MemoryError:\n print('bounded'); raise SystemExit(0)\nraise SystemExit(7)"
        result = subprocess.run([sys.executable, '-c', code], cwd=ROOT.parent,
                                capture_output=True, text=True, timeout=20)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn('bounded', result.stdout)

    def test_saved_certificates_replay_and_atlas_has_no_inherited_global_claims(self):
        from np.optimality.atlas import manifest
        atlas = manifest()
        self.assertEqual(atlas['ordered_cells'], atlas['problem_count'] ** 2)
        self.assertEqual(atlas['globally_proven_cells'], 0)
        for cell in atlas['cells']:
            self.assertTrue(all(v == 'not_proven' for k,v in cell.items() if k.endswith('optimality')))
        for name in ('or4_exact', 'or4_decision', 'or3_uniform2'):
            saved = json.loads((ROOT / f'results/optimality/{name}.json').read_text(encoding='utf-8'))
            self.assertTrue(verify_certificate(saved['certificate'])['independently_proven'])


if __name__ == '__main__':
    unittest.main()
