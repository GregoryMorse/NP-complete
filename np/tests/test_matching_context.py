"""Matching alternatives with fixed surrounding bijections and proof evidence."""

from dataclasses import replace
from itertools import product
import unittest

from np.families.boolean import TripleFormula
from np.families.set_matching import models
from np.optimality.proof_reuse import current_focused_receipt, matching_choice_components
from np.reductions import count_factor, decode_with_tag, encode_with_tag
from np.registry import registry
from np.research.matching_choices import routes, verify
from np.routing import build_path, route_registry


class MatchingContext(unittest.TestCase):
    def test_retained_adapters(self):
        for kind in ('1-in-3sat', 'positive-1-in-3sat'):
            for f in (TripleFormula(0, (), kind), TripleFormula(2, (), kind),
                      TripleFormula(4, ((1, 2, 3), (2, 1, 3)), kind),
                      TripleFormula(1, ((1, 1, 1),), kind)):
                before = build_path(kind, (), f)
                source = {x for x in product((False, True), repeat=f.nvars) if f.accepts(x)}
                for endpoint, mode in product(routes.ENDINGS, routes.CONTRACTS):
                    r = routes.through_prefix(before, endpoint, contract=mode)
                    q = routes.build(f, contract=mode).target
                    self.assertEqual((r.source_id, r.target_id), (kind, endpoint))
                    self.assertEqual(r.target.universe, 3*q.part_size)
                    self.assertEqual(r.target.sets, q.sets)
                    self.assertEqual(r.target.size, r.predicted_size)
                    self.assertEqual(sum(map(len, r.target.sets)), 3*len(q.triples))
                    if endpoint != 'x3c':
                        self.assertEqual(r.target.threshold, q.part_size)
                    actual = set(models(r.target))
                    if mode == 'decision':
                        self.assertEqual({r.encode(w) for w in source}, actual)
                        self.assertTrue(all(r.decode(y) in source for y in actual))
                    else:
                        self.assertEqual(count_factor(r), 1+int(mode == 'strict_division'))
                        pairs = set(product(source, range(count_factor(r))))
                        self.assertEqual({encode_with_tag(r, w, t) for w, t in pairs}, actual)
                        self.assertEqual({decode_with_tag(r, y) for y in actual}, pairs)

    def test_reject_bad_context(self):
        p = TripleFormula(3, ((1, 2, 3),))
        before = build_path(p.kind, (), p)
        for broken in (replace(before, target_id='positive-1-in-3sat'),
                       replace(before, counting='decision_only'), replace(before, encode=None)):
            with self.assertRaises(ValueError):
                routes.through_prefix(broken)
        with self.assertRaises(ValueError):
            routes.through_prefix(before, '3sat')

    def test_scoped_reuse_requires_checked_context(self):
        record = current_focused_receipt(verify.RECEIPT, verify.DECLARATIONS)
        self.assertIsNotNone(record)
        data = registry()
        catalogue = route_registry()
        roster = list(routes.consumers(data, catalogue))
        self.assertEqual(roster, record['registered_consumers'])
        self.assertEqual(record['prefixes']['complete_inventories'], 6*148)
        self.assertEqual(record['replay']['layouts'], 3*4383)
        self.assertEqual(matching_choice_components(data, []), [])
        # A stale adapter signature cannot stand in for the checked X3C map.
        old = next(step for step in data['implementations'] if step['id'] == 'SM05')
        changed = dict(data, implementations=[dict(step, options={'changed': True}) if step is old else step
                                              for step in data['implementations']])
        truncated = list(routes.consumers(changed, catalogue))
        self.assertEqual(truncated, [row for row in roster if row['target'] != 'x3c'])
        self.assertEqual(matching_choice_components(changed, []), [])
