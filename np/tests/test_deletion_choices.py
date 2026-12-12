"""One-deletion components, graph costs, raw counts and tagged witnesses."""

from itertools import product
from math import prod
import unittest

from np.families.deletions import GraphDeletion, KINDS, brute
from np.model import CNF
from np.optimality.proof_reuse import current_focused_receipt, deletion_choice_components
from np.reductions import count_factor, decode_with_tag, encode_with_tag, identity, recover_count
from np.registry import registry
from np.research.deletion_choices import routes, verify
from np.transforms.deletions import threecnf_to_deletion


def size(q):
    return q.graph.nvertices, len(q.graph.edges), q.threshold


class DeletionChoiceTests(unittest.TestCase):
    def test_graph_singletons_beyond_emitted_sizes(self):
        for kind, r in product(KINDS, range(2, 19)):
            q = GraphDeletion(routes.block(r, kind), 1, kind)
            self.assertFalse(q.accepts((False,)*q.slots))
            self.assertEqual([x.index(True) for x in brute(q)], list(range(r)))
            two_paths = kind == routes.OCT and r % 2 == 0 or kind == routes.FVS and r == 2
            self.assertEqual(size(q), (r + 2*two_paths, r + 3*two_paths, 1))

    def test_costs_and_filter(self):
        for kind, a in product(KINDS, range(34)):
            p = CNF(a, ())
            exact, strict = (routes.build(p, kind, contract=c) for c in ('exact', 'strict_division'))
            before = size(threecnf_to_deletion(p, target_id=kind).target)
            self.assertTrue(all(i <= j for i, j in zip(size(exact.target), before)))
            for t, r in enumerate((exact, strict)):
                d = 1 if not t else 3 if kind in (routes.OCT, routes.FVS) and a % 2 == 0 else 2
                self.assertEqual(d, count_factor(r))
                self.assertEqual(prod(r.metadata['radices']), d << a)
                b = a + (d == 2)
                if kind in (routes.DFVS, routes.FAS):
                    v = m = 2*b
                elif kind == routes.FVS:
                    v = 2*b + 2*(b % 2)
                    m = v + (b == 1)
                else:
                    v = 3*b + b % 2
                    m = (7*b+1)//2 + (b == 1)
                self.assertEqual(size(r.target)[:2], (v+3*(d == 3), m+3*(d == 3)))
                w = tuple(j % 3 == 0 for j in range(a))
                for tag in range(d):
                    self.assertEqual(decode_with_tag(r, encode_with_tag(r, w, tag)), (w, tag))
            smaller = any(i < j for i, j in zip(size(strict.target)[:2], size(exact.target)[:2]))
            self.assertEqual(smaller, kind == routes.FVS and a == 1)
            self.assertEqual([count_factor(r) for r in routes.counting_frontier(p, kind)],
                             [1, 2] if smaller else [1])

    def test_complete_source_and_target_fibers(self):
        for kind in KINDS:
            for p in (CNF(0, ()), CNF(0, ((),)), CNF(2, ((1,), (-1,))),
                      CNF(2, ((1,), (1, 1), (-2, 2))), CNF(3, ((-2,),)), CNF(4, ())):
                source = {x for x in product((False, True), repeat=p.nvars) if p.accepts(x)}
                decision, exact, strict = [routes.build(p, kind, contract=c) for c in routes.CONTRACTS]
                raw = set(brute(decision.target))
                self.assertEqual(raw, {decision.encode(w) for w in source})
                self.assertTrue(all(decision.decode(y) in source for y in raw))
                self.assertEqual(bool(raw), bool(source))
                if source and decision.metadata['unused']:
                    self.assertLess(len(raw), len(source))
                for r in (exact, strict):
                    actual = set(brute(r.target))
                    pairs = set(product(source, range(count_factor(r))))
                    self.assertEqual({decode_with_tag(r, y) for y in actual}, pairs)
                    self.assertEqual({encode_with_tag(r, w, t) for w, t in pairs}, actual)
                    self.assertEqual(recover_count(r, len(actual)), len(source))
                    self.assertEqual(len(actual) > len(source), bool(source) and r is strict)
                    self.assertTrue(all(sum(w) == r.target.threshold for w in actual))

    def test_mixed_kernel_and_noncontiguous_free_slots(self):
        p = CNF(8, ((-6, 2, 4), (2, 4, -6), (7, -7), (2, -6), (4,)))
        for kind in KINDS:
            r = routes.through_prefix(identity(p, problem_id='3sat'), kind, contract='strict_division')
            self.assertEqual(r.metadata['unused'], 5)
            self.assertEqual(count_factor(r), 2)
            for w in product((False, True), repeat=p.nvars):
                if p.accepts(w):
                    for t in (0, 1):
                        self.assertEqual(decode_with_tag(r, encode_with_tag(r, w, t)), (w, t))

    def test_bad_inputs(self):
        p = CNF(1, ((1,),))
        for args in ((CNF(4, ((1, 2, 3, 4),)), routes.FVS), (p, 'sat')):
            with self.assertRaises(ValueError):
                routes.build(*args)
        with self.assertRaises(ValueError):
            routes.through_prefix(identity(p), routes.OCT)
        with self.assertRaises(ValueError):
            routes.build(p, routes.FVS, contract='unknown')
        r = routes.build(p, routes.FVS, contract='strict_division')
        for d in (-1, True, 3):
            with self.assertRaises(ValueError):
                r.encode_tagged((True,), d)
        with self.assertRaises(ValueError):
            r.encode((False,))
        with self.assertRaises(ValueError):
            r.decode((False,)*r.target.slots)
        with self.assertRaises(ValueError):
            recover_count(r, 1)

    def test_current_receipt_and_prefix_requirement(self):
        receipt = current_focused_receipt(verify.RECEIPT, verify.DECLARATIONS)
        self.assertIsNotNone(receipt)
        self.assertEqual(receipt['prefixes']['checks'], 6*192)
        self.assertEqual(receipt['replay']['profiles'], 112)
        self.assertEqual(receipt['boundaries']['inputs'], 526)
        for key in ('boundaries', 'prefixes'):
            batch = receipt[key]
            self.assertEqual(batch['complete_inventories'], batch['checks'])
            self.assertEqual(batch['raw'] + batch['decomposed'], batch['checks'])
        self.assertEqual(receipt['census']['graph_kind_pairs'],
                         2*sum(2**(n*(n-1)//2) for n in range(7)) + 2*sum(2**(n*(n-1)) for n in range(5)))
        self.assertEqual(deletion_choice_components(registry(), []), [])
