"""Ordinary table assignments, count tags and independent small minima."""

from collections import Counter
from itertools import product
from math import prod
import unittest

from np.families.csp import count, models
from np.model import CNF
from np.reductions import count_factor, decode_with_tag, encode_with_tag, recover_count
from np.research.finite_tables.compiled import routes
from np.tests.test_subset_choices import examples, sources
from np.transforms.constraints import csp_to_binary, sat_to_csp


def profiles():
    yield from examples()
    yield CNF(3, ((3, -1, 2), (-1, 3, 2), (1, -3, 2, 1)))
    yield CNF(5, ((-5, 2, 4, -3), (3, 2, -1), (4, -1, -1), (-4, 4)))
    yield CNF(5, ((1, 2, 3, 4, 5), (1, 2, 3, 4), (2, 3, 4, 5)))
    yield CNF(5, ((1, 2, 3, 4), (-1, -2, 3, 4), (5,)))
    yield CNF(6, ((1, 2, 3, 4, -5, 6),))
    yield CNF(6, ((-1, 2, 3, 4), (4, 3, 2, -1), (2, -2), ()))
    yield CNF(7, ((1, -2, 3, -4, 5, -6, 7), (3,), (6,)))


def variants():
    for contract in routes.CONTRACTS:
        yield contract, False
    yield 'strict_division', True


def inventory(r, xs, strict):
    ys = list(models(r.target))
    actual = set(ys)
    d = 2 if strict else 1
    assert count_factor(r) == d
    assert len(ys) == len(actual) == count(r.target) == len(xs)*d
    assert recover_count(r, len(ys)) == len(xs)
    assert r.predicted_size == r.target.size and all(r.target.accepts(y) for y in actual)
    pairs = set(product(xs, range(d)))
    assert {decode_with_tag(r, y) for y in actual} == pairs
    assert {encode_with_tag(r, x, t) for x, t in pairs} == actual
    assert all(encode_with_tag(r, *decode_with_tag(r, y)) == y for y in actual)
    assert Counter(map(r.decode, ys)) == Counter({x: d for x in xs})
    return actual


def dominates(a, b):
    return all(x <= y for x, y in zip(a, b, strict=True))


def census():
    """Enumerate local factors up to three with and without a separate bit."""
    checked = 0
    for target, cap in routes.CAP.items():
        for size in range(4):
            for widths in product(range(cap+1, 8), repeat=size):
                # The first port distinguishes clauses of equal width.
                p = CNF(7+size, tuple((8+i, *range(1, d)) for i, d in enumerate(widths)))
                a, b = [routes.dimensions(p, target, 'strict_division', save_variable=v)
                        for v in (False, True)]
                assert (a == b) == (size == 0)
                if size:
                    assert a[0] == b[0]+1 and a[1] < b[1] and a[4] < b[4] and a[5] < b[5]
                for free, copies in product(range(2), product(range(1, 4), repeat=size)):
                    if free == 0 and prod(copies) == 1:
                        continue
                    d = sum(k*i for k, i in zip(widths, copies))
                    t = sum(k*(3*k-1)*i//2 for k, i in zip(widths, copies))
                    rival = (p.nvars+size+free, 2*(p.nvars+free)+d,
                             sum(widths), 2*sum(widths), t, 2*t)
                    assert dominates(a, rival) or dominates(b, rival)
                    checked += 1
    return checked


class ClauseTableTests(unittest.TestCase):
    def test_registered_comparison(self):
        p = CNF(3, ((1, 2, 3),))
        old = sat_to_csp(p).target
        old_binary = csp_to_binary(old).target
        self.assertEqual(routes.vector(old), (4, 8, 2, 5, 7, 18))
        self.assertEqual(routes.vector(old_binary), (5, 12, 4, 8, 15, 30))
        self.assertEqual(count(old), 7)
        self.assertEqual(count(old_binary), 7)
        new = routes.build(p, 'finite-csp').target
        self.assertEqual(routes.vector(new), (3, 6, 1, 3, 7, 21))
        for mode, flag, expected in (('exact', False, (4, 9, 3, 6, 12, 24)),
                                     ('strict_division', False, (5, 11, 3, 6, 12, 24)),
                                     ('strict_division', True, (4, 12, 3, 6, 24, 48))):
            r = routes.build(p, contract=mode, save_variable=flag)
            self.assertEqual(routes.vector(r.target), expected)
            self.assertEqual(count(r.target), 7 if mode == 'exact' else 14)

    def test_raw_assignments(self):
        for p in profiles():
            xs = sources(p)
            for target, (mode, flag) in product(routes.CAP, variants()):
                r = routes.build(p, target, contract=mode, save_variable=flag)
                self.assertEqual(routes.vector(r.target),
                                 routes.dimensions(p, target, mode, save_variable=flag))
                self.assertLessEqual(r.target.parameters['r_max'], routes.CAP[target])
                actual = inventory(r, xs, mode == 'strict_division')
                if prod(map(len, r.target.domains)) <= 4096:
                    self.assertEqual(actual, {y for y in product(*r.target.domains)
                                              if r.target.accepts(y)})

    def test_all_ternary_subsets(self):
        signed = tuple(product((1, -1), (2, -2), (3, -3)))
        for mask in range(256):
            p = CNF(3, tuple(r for i, r in enumerate(signed) if mask >> i & 1))
            xs = sources(p)
            self.assertEqual(len(xs), 8-mask.bit_count())
            for target, (mode, flag) in product(routes.CAP, variants()):
                r = routes.build(p, target, contract=mode, save_variable=flag)
                inventory(r, xs, mode == 'strict_division')

    def test_strict_options(self):
        self.assertGreater(census(), 1000)
        p = CNF(5, ((1, 2, 3, 4, 5), (1, 2, 3, 4), (-1, 2, 3, 4, 5)))
        for target in routes.CAP:
            r = routes.build(p, target, contract='strict_division', save_variable=True)
            self.assertEqual(r.metadata['clone'], 1)
            self.assertEqual(tuple(map(len, r.target.domains[5:])), (5, 8, 5))

    def test_wide_polynomial(self):
        p = CNF(64, (tuple(range(1, 65)),))
        for target in routes.CAP:
            r = routes.build(p, target)
            self.assertEqual(routes.vector(r.target), (65, 192, 64, 128, 6112, 12224))
            x = (False,)*63+(True,)
            self.assertEqual(r.encode(x)[-1], 63)
            self.assertEqual(r.decode(r.encode(x)), x)

    def test_invalid_inputs(self):
        p = CNF(2, ((1,),))
        for kw in (dict(contract='unknown'), dict(save_variable=True),
                   dict(target_id='sat'), dict(contract='strict_division', save_variable=1)):
            with self.assertRaises(ValueError):
                routes.build(p, **kw)
        r = routes.build(p, contract='strict_division')
        for tag in (-1, 2, True):
            with self.assertRaises(ValueError):
                r.encode_tagged((True, True), tag)
        with self.assertRaises(ValueError):
            r.encode((False, True))
        with self.assertRaises(ValueError):
            r.decode((0, 1, 1))
        with self.assertRaises(ValueError):
            recover_count(r, 3)
