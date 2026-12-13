"""Only admit the optional bank inside an audited exact prefix."""

from dataclasses import replace
from itertools import product
import unittest
from unittest.mock import patch

from np.model import CNF
from np.optimality.proof_reuse import current_focused_receipt, positive_bank_components
from np.reductions import decode_with_tag, encode_with_tag
from np.registry import registry
from np.research.positive_bank import routes, verify
from np.routing import build_path, route_registry
from np.families.boolean import triple_models


class BankContext(unittest.TestCase):
    def test_composed_words(self):
        path = next(r for r in routes.consumers(registry(), route_registry()) if r['source'] == 'sat')
        for p in (CNF(0, ()), CNF(0, ((),)), CNF(3, ((-1, 2), (-2, 1)))):
            before = build_path('sat', path['prefix'], p)
            ws = {w for w in product((False, True), repeat=p.nvars) if p.accepts(w)}
            for mode in routes.CONTRACTS:
                r = routes.through_prefix(before, contract=mode)
                actual = set(triple_models(r.target))
                choices = set(product(ws, range(1+int(mode == 'strict_division'))))
                self.assertEqual({encode_with_tag(r, w, t) for w, t in choices}, actual)
                self.assertEqual({decode_with_tag(r, y) for y in actual}, choices)
            with self.assertRaises(ValueError):
                routes.through_prefix(replace(before, counting='decision_only'))

    def test_scope_and_stale_evidence(self):
        receipt = current_focused_receipt(verify.RECEIPT, verify.DECLARATIONS)
        self.assertIsNotNone(receipt)
        data = registry()
        roster = list(routes.consumers(data, route_registry()))
        self.assertEqual(roster, receipt['registered_consumers'])
        self.assertEqual(len(roster), 49)
        self.assertEqual(receipt['prefixes']['complete_inventories'], 294)
        self.assertEqual(positive_bank_components(data, []), [])
        direct = dict(id='positive-exact-one-dense-layout', evidence='kernel_checked_component',
                      primitive_consumers=[routes.STEP])
        part, = positive_bank_components(data, [direct])
        self.assertEqual(part['registered_suffix_consumers'], [routes.STEP])
        changed = dict(data, implementations=[dict(s, options={'changed': True}) if s['id'] == routes.STEP
                                               else s for s in data['implementations']])
        self.assertEqual(positive_bank_components(changed, [direct]), [])
        short = dict(receipt, prefixes=dict(receipt['prefixes'], strict_division_negative=48))
        with patch('np.optimality.proof_reuse.current_focused_receipt', return_value=short):
            self.assertEqual(positive_bank_components(data, [direct]), [])
