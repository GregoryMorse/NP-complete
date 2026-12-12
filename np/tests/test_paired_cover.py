"""Paired SAT coverage, three domination contracts, and their proof boundaries."""

from collections import Counter
from itertools import product
import json
from unittest import TestCase
from unittest.mock import patch

from np.families.domination import dominating_models
from np.model import CNF
from np.optimality import proof_reuse
from np.reductions import count_factor, decode_with_tag, encode_with_tag, recover_count
from np.registry import registry
from np.research.paired_cover import routes, verify
from np.routing import route_registry
from np.transforms.domination import dominating_to_cover, sat_to_dominating


class PairedCoverTests(TestCase):
    def test_exact_construction_saves_the_graph_detour(self):
        p = CNF(3, ((1, 2, 3),))
        old = dominating_to_cover(sat_to_dominating(p).target, compact=True).target
        new = routes.build(p).target
        self.assertEqual((len(old.sets), old.universe, old.size.incidences), (13, 7, 22))
        self.assertEqual((len(new.sets), new.universe, new.size.incidences), (6, 4, 9))
        hit = routes.build(p, routes.HITTING).target
        self.assertEqual((hit.universe, len(hit.sets), hit.size.incidences), (6, 4, 9))
        self.assertEqual(hit.sets, tuple(tuple(j for j, s in enumerate(new.sets) if i in s)
                                         for i in range(new.universe)))
        for y in product((False, True), repeat=6):
            self.assertEqual(new.accepts(y), hit.accepts(y))

    def test_all_three_modes_expose_different_counts(self):
        p = CNF(2, ((1, 2),))
        for mode, count, size in [('decision', 5, (7, 8, 2)), ('exact', 3, (9, 12, 2)),
                                  ('strict_division', 6, (11, 13, 3))]:
            r = routes.build(p, routes.DOM, contract=mode)
            q = r.target
            self.assertEqual((q.graph.nvertices, len(q.graph.edges), q.threshold), size)
            words = list(dominating_models(q))
            self.assertEqual(len(words), count)
            if mode == 'decision':
                self.assertEqual(Counter(r.decode(y) for y in words),
                                 {(False, True): 2, (True, False): 2, (True, True): 1})
                self.assertRaises(ValueError, count_factor, r)
            else:
                self.assertEqual(recover_count(r, count), 3)
                for y in words:
                    self.assertEqual(encode_with_tag(r, *decode_with_tag(r, y)), y)

    def test_boundaries_and_empty_columns(self):
        for p in (CNF(0, ()), CNF(0, ((),)), CNF(2, ()), CNF(3, ((1, -1),)),
                  CNF(2, ((1,), (-1,))), CNF(2, ((1, 1), (1, 2), (1,))),
                  CNF(3, tuple(product((-1, 1), (-2, 2), (-3, 3))))):
            words = [w for w in product((False, True), repeat=p.nvars) if p.accepts(w)]
            for dst, mode in product(routes.TARGETS, ('exact', 'strict_division', 'decision')):
                verify.inventory(routes.build(p, dst, contract=mode), words, Counter())
        # Both selected coordinates are forced. No other support is needed.
        forced = routes.build(CNF(2, ((1,), (-2,))), routes.HITTING).target
        self.assertEqual(set(forced.sets), {(2,), (1,)})
        self.assertEqual(forced.universe, 4)
        self.assertEqual(routes.build(CNF(4, ((),))).target.universe, 1)
        self.assertEqual(routes.build(CNF(4, ((),))).target.size.incidences, 0)
        self.assertRaises(ValueError, routes.build, CNF(4, ((1,2,3,4),)), source_id='3sat')

    def test_budget_can_change_the_optimum(self):
        # Both clauses resolve to x. The untrimmed choice predicates differ
        # only above the budget, so this example needs the scope restriction.
        p, q = CNF(2, ((1, 2), (1, -2))), CNF(2, ((1,),))
        slow, fast = (routes.build(z, routes.HITTING).target for z in (p, q))
        self.assertEqual((len(slow.sets), slow.size.incidences), (4, 8))
        self.assertEqual((len(fast.sets), fast.size.incidences), (2, 3))
        for y in product((False, True), repeat=4):
            self.assertEqual(slow.accepts(y), fast.accepts(y))
        above = (True, True, False, True)
        self.assertTrue(all(any(above[j] for j in s) for s in slow.sets))
        self.assertFalse(all(any(above[j] for j in s) for s in fast.sets))

    def test_current_proofs_and_matrix_census(self):
        report = proof_reuse.current_focused_receipt(verify.RECEIPT, verify.DECLARATIONS)
        self.assertIsNotNone(report)
        self.assertEqual(report['generated_sha256'], verify.program_digest())
        self.assertEqual(report['matrix_census'], verify.matrix_census())
        self.assertEqual(report['three_variables'], verify.census.census())
        self.assertEqual(report['three_variables'], dict(
            antichains=15936, truth_tables=256, optimal=284, repair=228, optima_without_repair=56,
            row_packing_without_repair=48, isolated_without_either=8))
        self.assertEqual((report['matrix_census']['certified'], report['matrix_census']['budget_optimal']),
                         (311, 311))
        self.assertEqual(report['replay']['profiles'], len(list(verify.fixtures())))
        self.assertEqual(report['replay']['decision_excess'], 527)
        self.assertEqual(report['prefixes']['inventories'], 792)
        data = registry()
        rows = list(routes.consumers(data, route_registry()))
        self.assertEqual(report['registered_consumers'], rows)
        self.assertEqual(len({(r['source'], r['target']) for r in rows}), 132)
        self.assertEqual(proof_reuse.paired_cover_components(data, []), [])
        prior = json.loads((verify.ROOT / 'optimality_atlas.json').read_bytes())['shared_formal_components']['components']
        self.assertEqual(len(proof_reuse.paired_cover_components(data, prior)), 2)
        with patch.object(proof_reuse, 'current_focused_receipt', return_value=dict(report, generated_sha256='wrong')):
            self.assertEqual(proof_reuse.paired_cover_components(data, prior), [])
        incomplete = dict(report, components=dict(report['components'], tables=277))
        with patch.object(proof_reuse, 'current_focused_receipt', return_value=incomplete):
            self.assertEqual(proof_reuse.paired_cover_components(data, prior), [])
        entry = next(r for r in data['implementations'] if r['id'] == 'K25-dom-cover')
        entry['options']['compact'] = False
        self.assertEqual(proof_reuse.paired_cover_components(data, prior), [])

    def test_isolated_assignment_cycle(self):
        for n in range(2, 11):
            p = CNF(n, tuple((-(i+1), (i+1) % n + 1) for i in range(n)))
            for dst in (routes.COVER, routes.HITTING):
                result = routes.build(p, dst)
                q = result.target
                self.assertEqual((q.universe, len(q.sets), q.size.incidences), (2*n, 2*n, 4*n))
                words = [(False,)*n, (True,)*n]
                verify.inventory(result, words, Counter())

    def test_repair_is_not_necessary(self):
        census = verify.census
        tape = (5, 3, 24, 9, 18, 36)
        accepted = [14, 21, 49]
        self.assertEqual(census.status(tape), sum(1 << v for v in accepted))
        self.assertFalse(census.repairs(tape, accepted))
        self.assertEqual(census.minimal_cost(census.status(tape)), (6, 12, 2))
        blockers = census.pack(accepted, 6)
        self.assertEqual(len(set(blockers)), 6)
        for w in blockers:
            self.assertLessEqual(w.bit_count(), 3)
            self.assertNotIn(w, accepted)
            for u in blockers:
                if w != u:
                    self.assertTrue(any(v & (w | u) == v for v in accepted))

    def test_strict_component_minima(self):
        for n in range(2, 11):
            p = CNF(n, tuple((-(i+1), (i+1) % n + 1) for i in range(n)))
            for endpoint in (routes.COVER, routes.HITTING):
                r = routes.build(p, endpoint, componentwise=True, contract='strict_division')
                q = r.target
                self.assertEqual(q.threshold, n+1)
                self.assertEqual(q.size.incidences, 4*n+2)
                self.assertEqual(sorted([len(q.sets), q.universe]), [2*n+1, 2*n+2])
                verify.inventory(r, [(False,)*n, (True,)*n], Counter())

    def test_all_component_tables_and_costs(self):
        library = verify.local_tables
        report = proof_reuse.current_focused_receipt(verify.RECEIPT, verify.DECLARATIONS)
        self.assertIsNotNone(report)
        stats = report['components']
        self.assertEqual((stats['tables'], stats['products'], stats['inventories']), (278, 305, 2332))
        self.assertEqual((stats['improved_tables'], stats['improved_products']), (231, 252))
        self.assertEqual((stats['repaired'], stats['isolated']), (250, 28))
        for n in range(4):
            self.assertEqual(len(library.library(n)), 1 << (1 << n))
            for truth, tape in library.library(n).items():
                masks = tuple(library.mask(n, row) for row in tape)
                for w in range(1 << (2*n)):
                    expected = any(ok and w == library.choices(a)
                                   for a, ok in zip(library.valuations(n), truth))
                    self.assertEqual(w.bit_count() <= n and all(w & m for m in masks), expected)
                if n == 3:
                    self.assertEqual(library.cost(tape), verify.census.minimal_cost(verify.census.status(masks)))
        self.assertRaises(ValueError, library.library, 4)

    def test_block_composition_and_relabeling(self):
        # Disjoint mixed-polarity components over interleaved variable numbers.
        p = CNF(7, ((1, 5), (1, -5), (-2, 7), (2, -7), (4, -4), (1, 5, 6)))
        words = [w for w in product((False, True), repeat=7) if p.accepts(w)]
        self.assertEqual(len(words), 32)
        for endpoint in (routes.COVER, routes.HITTING):
            old = routes.build(p, endpoint)
            for mode in ('decision', 'exact', 'strict_division'):
                r = routes.build(p, endpoint, contract=mode, componentwise=True)
                self.assertLess(r.target.size.incidences, old.target.size.incidences)
                verify.inventory(r, words, Counter())
        chain = CNF(5, ((-1, 2), (-2, 3), (-3, 4), (-4, 5)))
        self.assertRaises(ValueError, routes.build, chain, componentwise=True)
        self.assertRaises(ValueError, routes.build, p, routes.DOM, componentwise=True)
        # One empty component proves emptiness even beside an unsupported block.
        dead = CNF(6, chain.clauses + ((6,), (-6,)))
        for mode in ('exact', 'strict_division'):
            q = routes.build(dead, routes.HITTING, contract=mode, componentwise=True)
            self.assertEqual(q.target.sets, ((),))
            verify.inventory(q, [], Counter())
        unate = CNF(5, ((-1, 2), (2, 3, 4), (4, -5)))
        expected = [w for w in product((False, True), repeat=5) if unate.accepts(w)]
        verify.inventory(routes.build(unate, componentwise=True), expected, Counter())

    def test_mixed_row_penalty(self):
        # All 65,536 systems over two single-variable components.
        budget = [w for w in range(16) if w.bit_count() <= 2]
        hits = [sum(1 << w for w in budget if t & w) for t in range(16)]
        full = sum(1 << w for w in budget)
        bounds = {sum(1 << (x | y) for x, y in product(a, b)): len(a)+len(b)
                  for a, b in product(((1,), (4,), (1, 4)), ((2,), (8,), (2, 8)))}
        count = Counter()
        for tests in verify.subsets(range(16)):
            f = full
            for t in tests:
                f &= hits[t]
            if f not in bounds:
                continue
            loss = sum(min((t & 5).bit_count(), (t & 10).bit_count()) for t in tests)
            mass = sum(t.bit_count() for t in tests)
            self.assertGreaterEqual(mass, bounds[f]+loss)
            count['products'] += 1
            count['mixed'] += loss > 0
            count['minima'] += mass == bounds[f]
        self.assertEqual(count, dict(products=7456, mixed=7431, minima=9))
        # The inequality is sharp for x fixed true and y=z. Insert the unusable
        # slot for false x into one implication. Its smaller side costs one.
        base = (8, 18, 36, 34, 20)
        mixed = (8, 18, 36, 35, 20)
        census = verify.census
        self.assertEqual(census.status(base), census.status(mixed))
        self.assertEqual(census.minimal_cost(census.status(mixed)), (5, 9, 2))
        self.assertEqual(sum(m.bit_count() for m in mixed), 10)
