"""Independent cost comparison and exhaustive oriented OR witnesses."""

from collections import Counter
from itertools import combinations_with_replacement, product
import unittest

from np.families.boolean import triple_count, triple_models
from np.model import CNF
from np.reductions import encode_with_tag, decode_with_tag
from np.research.positive_bank import terminal, routes


def census():
    """All multisets of up to three ordered signed clauses over two labels."""
    rows = tuple(product((1, -1, 2, -2), repeat=3))
    partial = tuple(sorted(product((None, False, True), repeat=2), key=lambda x: x.count(None)))
    counts = Counter()
    for masks in (terminal.ONE, terminal.BOTH):
        port_signs = {}
        assignments = {}
        for c in rows:
            # Bits 0,1 record positive ports and bits 2,3 record negative ports.
            signals = set()
            for mask in masks:
                labels = {(-x if b else x) for b, x in zip(mask, c)}
                signals.add(sum(1 << (abs(x)-1+2*int(x < 0)) for x in labels))
            port_signs[c] = signals
            allowed = 0
            for i, word in enumerate(partial):
                yes, unknown = 0, 0
                for x in c:
                    v = word[abs(x)-1]
                    if v is None:
                        unknown += 1
                    else:
                        yes += v == (x > 0)
                if yes+unknown >= 1 and yes <= (1 if masks == terminal.ONE else 2):
                    allowed |= 1 << i
            assignments[c] = allowed
        for m in range(4):
            for clauses in combinations_with_replacement(rows, m):
                signs = {0}
                allowed = (1 << len(partial))-1
                for c in clauses:
                    signs = {prev | more for prev in signs for more in port_signs[c]}
                    allowed &= assignments[c]
                direct = min((s & (s >> 2)).bit_count() for s in signs)
                best = partial[(allowed & -allowed).bit_length()-1].count(None)
                if not allowed or direct != best:
                    raise AssertionError((clauses, masks, direct, best))
                counts[len(masks), direct] += 1
    return counts


class TerminalTests(unittest.TestCase):
    def test_partial_assignments(self):
        self.assertEqual(census(), {(3, 0): 10821, (3, 1): 36504, (3, 2): 580,
                                    (6, 0): 32511, (6, 1): 15138, (6, 2): 256})

    def verify_plan(self, p, masks, *, tagged=False):
        signed = terminal.signed(p, masks)
        n, m = p.nvars, len(p.clauses)
        self.assertEqual((signed.target.nvars, len(signed.target.clauses)), (n+5*m, 4*m))
        visible = {(-x if b else x) for row, mask in zip(p.clauses, masks)
                   for x, b in zip(row, mask)}
        split = {x for x in visible if x > 0 and -x in visible}
        self.assertEqual(routes.polarities(signed.target)[1], split)
        xs = {w for w in product((False, True), repeat=n) if p.accepts(w)}
        self.assertEqual({signed.encode(w) for w in xs}, set(triple_models(signed.target)))
        for d in ((1, 2) if tagged else (1,)):
            result = terminal.build(p, masks, contract='exact' if d == 1 else 'strict_division')
            q = result.target
            sizes = routes.dimensions(n+5*m, 4*m, len(split), strict=d == 2)
            self.assertEqual((q.nvars, len(q.clauses), q.parameters['L']), sizes)
            ys = set(triple_models(q))
            self.assertEqual(triple_count(q), d*len(xs))
            pairs = set(product(xs, range(d)))
            self.assertEqual({encode_with_tag(result, w, t) for w, t in pairs}, ys)
            self.assertEqual({decode_with_tag(result, w) for w in ys}, pairs)

    def test_all_one_clause_masks(self):
        for row in product((1, -1, 2, -2, 3, -3), repeat=3):
            for m in terminal.BOTH:
                self.verify_plan(CNF(3, (row,)), (m,))

    def test_two_families_improve(self):
        p = CNF(3, ((1, 2, 3), (1, 2, -3)))
        for w in product((False, True), repeat=3):
            with self.assertRaises(ValueError):
                terminal.phase_masks(p, w, both=False)
        best = terminal.phase_masks(p, (True, False, False))
        self.assertEqual(terminal.build(p, best).target.nvars, 13)
        self.assertEqual(min(terminal.build(p, m).target.nvars for m in product(terminal.ONE, repeat=2)), 16)
        for masks in product(terminal.BOTH, repeat=2):
            self.verify_plan(p, masks, tagged=True)

    def test_boundaries(self):
        self.verify_plan(CNF(0, ()), (), tagged=True)
        self.verify_plan(CNF(2, ()), (), tagged=True)
        self.verify_plan(CNF(1, ((1, 1, 1), (-1, -1, -1))), terminal.ONE[:2], tagged=True)
        for clauses, masks in ((((),), terminal.ONE[:1]), (((1, 1),), terminal.ONE[:1]),
                               (((1, 1, 1),), ()), (((1, 1, 1),), ((False, False, False),)),
                               (((1, 1, 1),), ((1, 0, 0),))):
            with self.assertRaises(ValueError):
                terminal.build(CNF(1, clauses), masks)
