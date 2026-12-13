"""Independent checks for the all-width uniform NAE lower bound."""

from collections import Counter
from functools import reduce
from itertools import combinations, combinations_with_replacement, product
from operator import or_
import unittest

from np.families.boolean import TripleFormula
from np.model import CNF
from np.research.nae_reverse.fibers.routes import build


def census(k):
    """For small k, try the stronger three-input additive obstruction on k rows.

    Ignore all private correlations. Each response can choose its own unary
    exclusion, or one of the two opposite exclusions of a signed pair.
    """
    ports = k+1
    words = 1 << ports
    full = (1 << words)-1
    wanted = full-1-(1 << (words-1))
    bits = [sum(1 << x for x in range(words) if x >> i & 1) for i in range(ports)]
    shapes = [(full, m, full ^ m) for m in bits]
    for a, b in combinations(bits, 2):
        for c in (b, full ^ b):
            shapes.append((a | c, full ^ (a & c)))
    stats = Counter()
    for profile in combinations_with_replacement(shapes, k):
        stats['shapes'] += 1
        states = {full}
        for choices in profile:
            states = {s & m for s in states for m in choices if s & m}
        allowed = [s for s in states if s & wanted == s]
        if reduce(or_, allowed, 0) != wanted:
            stats['missing'] += 1
            continue
        columns = {sum(1 << j for j, t in enumerate(allowed) if t >> i & 1)
                   for i in range(1, words-1)}
        if any(not (a & b) and (a | b) in columns for a, b in combinations(columns, 2)):
            stats['additive'] += 1
        else:
            stats['unresolved'] += 1
    return dict(stats)


def profiles():
    for k in range(1, 8):
        p = CNF(k, (tuple(range(1, k+1)),))
        for mode in ('decision', 'strict_division'):
            yield k, build(p, contract=mode).target
    for signs in product((-1, 1), repeat=3):
        p = CNF(3, (tuple((i+1)*s for i, s in enumerate(signs)),))
        yield 3, build(p, contract='strict_division').target
    for tape in ((), ((1, 1, 1),), ((-1, 1, 1),), ((2, 2, -3), (2, 4, 4)),
                 ((-1, 2, 5), (3, -5, 6), (1, -6, 4)), ((-5, 6, 7), (7, -6, 1))):
        yield 3, TripleFormula(7, tape, 'nae-3sat')


def fibers(k, q):
    """Count ordinary words separately in both phases with XOR decoding."""
    result = [[0]*(1 << k) for _ in range(2)]
    for y in product((False, True), repeat=q.nvars):
        if q.accepts(y):
            x = sum((y[i+1] != y[0]) << i for i in range(k))
            result[int(y[0])][x] += 1
    return result


class NaeWidthTests(unittest.TestCase):
    def test_four_input_relaxation(self):
        self.assertEqual(census(3), dict(shapes=816, missing=746, additive=70))
        self.assertEqual(census(4), dict(shapes=20475, missing=19425, additive=1050))

    def test_phase_and_boundary(self):
        for k, q in profiles():
            a, b = fibers(k, q)
            self.assertEqual(a, b)
            if a[0] == 0 and min(a[1:]) > 0 and len(set(a[1:])) == 1 and k >= 3:
                self.assertGreaterEqual(len(q.clauses), k+1)

    def test_width_exception_and_gap(self):
        for k in range(2, 7):
            p = CNF(k, (tuple(range(1, k+1)),))
            cheap = build(p, contract='decision').target
            raw = build(p, contract='strict_division').target
            lo, hi = fibers(k, cheap)[0], fibers(k, raw)[0]
            self.assertEqual(len(cheap.clauses), k-1)
            self.assertEqual(len(raw.clauses), 3*k-5)
            self.assertEqual(hi, [0]+[1]*((1 << k)-1))
            self.assertEqual(lo[0], 0)
            self.assertEqual(min(lo[1:]), 1)
            self.assertEqual(max(lo[1:]) > 1, k >= 3)
            self.assertEqual(sum(sum(row) for row in fibers(k, raw)), 2*((1 << k)-1))
