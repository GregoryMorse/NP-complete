"""Runtime admission of Lean-proved cycle orbit products and source factors."""

import copy
import itertools as it
import unittest
from dataclasses import replace

from np.counting_contracts import (evaluate_contract, evaluated_route_factor,
    factor_contract, factor_fields, registry_factor, validate_factor_fields)
from np.graphs import Graph, brute_cycles, cycles
from np.hamiltonian import cycle_to_cnf, undirected_to_directed
from np.model import CNF
from np.reductions import (count_factor, decode_with_tag, encode_with_tag,
    has_tagged_witnesses, identity, recover_count)
from np.registry import build_reduction, registry
from np.routing import build_path, certified_recoverable
from np.solvers import models
from np.tests.test_hamiltonian import all_graphs
from np.tools.build_hamiltonian_counting import upgrade_entries
from np.verify import audit_witnesses


def cases(directed):
    for n in range(4):
        yield from all_graphs(n, directed)
    yield Graph(4, (), directed)
    yield Graph(4, ((0, 1), (1, 2), (2, 3), (3, 0)), directed)
    yield Graph(4, tuple((u, v) for u in range(4) for v in range(4) if u != v), directed)


class HamiltonianCountingTests(unittest.TestCase):
    def test_registry_products_and_source_factors_on_complete_small_graphs(self):
        entries = [e for e in registry()['implementations'] if e.get('tagged_witnesses')]
        self.assertEqual(len(entries), 7)
        strict = set()
        profiles = 0
        for entry in entries:
            self.assertTrue(certified_recoverable(entry))
            directed = entry['source'] == 'directed-hamiltonian-cycle'
            for graph in cases(directed):
                reduction = build_reduction(entry['id'], graph)
                self.assertTrue(has_tagged_witnesses(reduction))
                source = list(brute_cycles(graph))
                target = list(cycles(reduction.target) if entry['id'] == 'H04D'
                              else models(reduction.target))
                audit_witnesses(reduction, source, target)
                factor = registry_factor(entry, graph)
                self.assertEqual(count_factor(reduction), factor)
                self.assertEqual(recover_count(reduction, len(target)), len(source))
                if source and factor > 1:
                    strict.add(entry['id'])
                    exact = build_reduction(entry['exact_comparison'], graph)
                    exact_targets = list(cycles(exact.target) if entry['id'] == 'H04D'
                                         else models(exact.target))
                    audit_witnesses(exact, source, exact_targets)
                    self.assertGreater(len(target), len(exact_targets))
                # Check the numerical tag convention directly from each actual target.
                for witness in target:
                    order = (witness if entry['id'] == 'H04D' else tuple(
                        next(u for u in range(graph.nvertices)
                             if witness[u*graph.nvertices+p]) for p in range(graph.nvertices)))
                    k = order.index(0)
                    rooted = order[k:]+order[:k]
                    phase = int(not directed and rooted[1] > rooted[-1])
                    expected = phase if entry.get('options', {}).get('root', True) else phase*graph.nvertices+k
                    self.assertEqual(decode_with_tag(reduction, witness)[1], expected)
                profiles += 1
        self.assertEqual(strict, {e['id'] for e in entries})
        self.assertEqual(profiles, 221)

    def test_mixed_radix_composition_and_dynamic_route_factor_program(self):
        lookup = {e['id']: e for e in registry()['implementations']}
        for n in (0, 2, 3, 4):
            graph = Graph(n, tuple(it.combinations(range(n), 2)), False)
            for second in ('H01-dhc-sat', 'H01D-dhc-sat', 'H01D-dhc-3sat'):
                steps = ['H04D', second]
                reduction = build_path('undirected-hamiltonian-cycle', steps, graph)
                expected = list(brute_cycles(graph))
                actual = list(models(reduction.target))
                audit_witnesses(reduction, expected, actual)
                fields = factor_fields([lookup[s] for s in steps])
                self.assertTrue(validate_factor_fields(fields, [lookup[s] for s in steps]))
                factor = 2 if n < 3 or second == 'H01-dhc-sat' else 2*n
                self.assertEqual(count_factor(reduction), factor)
                snapshots = reduction.metadata['parameter_snapshots']
                self.assertEqual(evaluated_route_factor(fields, snapshots), factor)
                if second != 'H01-dhc-sat':
                    broken = copy.deepcopy(fields)
                    broken['count_factor_program'][1]['contract']['rooted'] = True
                    self.assertFalse(validate_factor_fields(broken, [lookup[s] for s in steps]))
                for source in expected:
                    for tag in range(factor):
                        witness = encode_with_tag(reduction, source, tag)
                        self.assertEqual(decode_with_tag(reduction, witness), (source, tag))

    def test_tag_contract_corruptions_are_rejected_even_when_counts_match(self):
        graph = Graph(3, ((0, 1), (1, 2), (2, 0)), False)
        reduction = cycle_to_cnf(graph, root=False, canonical_orientation=False)
        source, target = list(brute_cycles(graph)), list(models(reduction.target))
        mutants = (
            replace(reduction, encode_tagged=lambda w, tag: reduction.encode_tagged(w, 0)),
            replace(reduction, decode_tagged=lambda w: (reduction.decode(w), 0)),
            replace(reduction, decode_tagged=None),
            replace(reduction, decode_tagged=lambda w: (reduction.decode(w), True)),
            replace(reduction, decode_tagged=lambda w: (reduction.decode(w), 6)),
            replace(reduction, metadata=reduction.metadata | {'count_factor': 3}),
        )
        for mutant in mutants:
            with self.assertRaises(AssertionError):
                audit_witnesses(mutant, source, target)

    def test_empty_small_graphs_and_invalid_tags_and_options(self):
        for directed in (True, False):
            for n in range(2 if directed else 3):
                graph = Graph(n, (), directed)
                for width_three in (False, True):
                    reduction = cycle_to_cnf(graph, root=False, canonical_orientation=False,
                                             width_three=width_three)
                    self.assertEqual((count_factor(reduction), reduction.target.nvars), (1, 0))
                    self.assertEqual(reduction.target.clauses, ((),))
                    audit_witnesses(reduction, (), ())
        graph = Graph(3, ((0, 1), (1, 2), (2, 0)), False)
        reduction = undirected_to_directed(graph)
        for tag in (-1, 2, True, 0.0, None):
            with self.assertRaises(ValueError):
                encode_with_tag(reduction, (0, 1, 2), tag)
            with self.assertRaises(ValueError):
                reduction.encode_tagged((0, 1, 2), tag)
        with self.assertRaises(ValueError):
            decode_with_tag(reduction, (0, 2, 2))
        with self.assertRaises(ValueError):
            encode_with_tag(reduction, (0, 2, 1))
        for n in range(4):
            with self.assertRaises(ValueError):
                cycle_to_cnf(Graph(n, (), False), root=False)
        for options in ({'root': 1}, {'width_three': 0}, {'canonical_orientation': None}):
            with self.assertRaises(ValueError):
                cycle_to_cnf(graph, **options)
        unit = identity(CNF(1, ()))
        self.assertEqual(decode_with_tag(unit, encode_with_tag(unit, (True,))), ((True,), 0))

    def test_factor_contract_whitelist_rejects_forged_sources_and_expressions(self):
        entry = next(e for e in registry()['implementations'] if e['id'] == 'H01U-uhc-sat')
        contract = factor_contract(entry)
        for n in range(8):
            self.assertEqual(evaluate_contract(contract, {'n_v': n, 'directed': False}),
                             1 if n < 3 else 2*n)
        for values in ({'n_v': True, 'directed': False}, {'n_v': -1, 'directed': False},
                       {'n_v': 3, 'directed': 0}, {'n_v': 3, 'directed': True}, {'n_v': 3}):
            with self.assertRaises(ValueError):
                evaluate_contract(contract, values)
        for changes in ({'count_factor_formula': 'observed ratio'}, {'count_factor': 6},
                        {'source': 'sat'}, {'target': 'tsp'}, {'function': 'identity'},
                        {'options': {'root': False, 'canonical_orientation': True}}):
            self.assertIsNone(factor_contract(entry | changes))
        with self.assertRaises(ValueError):
            evaluate_contract(contract | {'rooted': 0}, {'n_v': 3, 'directed': False})
        with self.assertRaises(ValueError):
            registry_factor(entry, Graph(3, (), True))
        with self.assertRaises(ValueError):
            registry_factor(entry, CNF(3, ()))

    def test_registry_admission_is_idempotent_and_keeps_size_scope(self):
        data = registry()
        before = copy.deepcopy(data)
        self.assertEqual(len(upgrade_entries(data)), 7)
        self.assertEqual(data, before)
        self.assertEqual(len(data['implementations']), 328)
        for entry in data['implementations']:
            if entry.get('tagged_witnesses'):
                self.assertIn('not', entry['optimality_status'])
                self.assertTrue(entry['uniform_fiber_proved'])


if __name__ == '__main__':
    unittest.main()
