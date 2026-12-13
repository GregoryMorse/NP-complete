"""Cross-check the Clique frontier independently of the cutoff rules."""

from itertools import combinations, combinations_with_replacement, product
from math import comb
import unittest

from np.model import CNF
from np.reductions import count_factor, decode_with_tag, encode_with_tag, recover_count
from np.research.subset_choices import routes
from np.tests.test_subset_choices import models, sources


def wide_examples():
    # The normalized widths hit the feasible tie at V=15 and both sides of V=13.
    for n, d in ((3, 3), (4, 3), (5, 3), (6, 3), (4, 4), (5, 4), (5, 5), (6, 6)):
        yield CNF(n, (tuple((-1)**i * i for i in range(1, d+1)),))
    yield CNF(4, ((1, -2, 3, 4), (-1, 2, -3, -4)))
    yield CNF(4, ((-2, -3, -4, 1), (-2, -3, 4), (1, 3)))
    yield CNF(4, ((-2, -3, -4, 1), (2, 4), (1, 3)))
    yield CNF(4, ((-2, -3, -4, 1), (2, 4), (1,)))
    yield CNF(4, ((1, 2, 2, 3, 4, 3), (2, 1, 3, 4), (-3, 3)))
    yield CNF(4, ((1, 2, -3, -4), ()))
    yield CNF(4, ((-1, 2, 3, 4), (1,), (-1,)))
    yield CNF(4, ((1, 2, 3, 4, -1),))


def cost(n, widths, copies, free=False):
    """Count allowed pairs directly, without complementing an edge total."""
    blocks = [c*d for c, d in zip(copies, widths, strict=True)]
    v = 2*n+sum(blocks)
    e = 4*comb(n, 2) + sum(a*b for a, b in combinations(blocks, 2))
    e += sum(c*sum(2*n-i for i in range(1, d+1)) for d, c in zip(widths, copies, strict=True))
    return (v+2, e+2*v) if free else (v, e)


def pareto(points):
    best = None
    for v, e in sorted(points):
        if best is None or e < best:
            yield v, e
            best = e


def selected(p, edges_first):
    return routes.build(p, 'clique', source_id='sat', contract='strict_division', edges_first=edges_first)


def check_cube_weights(limit=8):
    total = tight = 0
    for d in range(1, limit+1):
        words = [set(indices) for k in (1, 2) for indices in combinations(range(d), k)]
        for row in product((False, True, None), repeat=d):
            if True not in row:
                continue
            accepted = [w for w in words if all(b is None or b == (i in w) for i, b in enumerate(row))]
            weight = sum(d if len(w) == 1 else 1 for w in accepted)
            price = d + row.count(None)
            if weight > price:
                raise AssertionError((row, weight, price))
            total += 1
            tight += weight == price
    return dict(cubes=total, tight=tight, max_width=limit)


class CliqueChoiceTests(unittest.TestCase):
    def test_local_weights(self):
        self.assertEqual(check_cube_weights(), dict(cubes=9330, tight=1793, max_width=8))

    def test_all_small_multiplicities(self):
        # Include combined multipliers, repeats and cases where the shortest
        # clause isn't first. Compare costs rather than tied clause identities.
        for n in range(1, 8):
            for m in range(5):
                for ds in combinations_with_replacement(range(1, n+1), m):
                    widths = ds[::-1]
                    sizes = set()
                    for copies in product(range(1, 4), repeat=m):
                        sizes.add(cost(n, widths, copies, True))
                        if any(c > 1 for c in copies):
                            sizes.add(cost(n, widths, copies))
                    actual = []
                    for i in routes._frontier(n, widths):
                        c = [1+int(i == j) for j in range(m)]
                        actual.append(cost(n, widths, c, i is None))
                    self.assertEqual(actual, list(pareto(sizes)), (n, widths))

    def test_exact_and_strict_endpoints(self):
        for p in wide_examples():
            exact = routes.build(p, 'clique', source_id='sat')
            ask = routes.build(p, 'clique', source_id='sat', contract='decision')
            self.assertEqual(ask.target, exact.target)
            self.assertEqual(count_factor(ask), 1)
            xs = sources(p)
            widths = tuple(map(len, routes.clauses(p)))
            self.assertEqual(set(models(exact.target, p, 'exact')), set(map(exact.encode, xs)))
            if 0 not in widths:
                self.assertEqual(routes.vector(exact.target)[:2], cost(p.nvars, widths, (1,)*len(widths)))
            options = routes.clique_frontier(p)
            for edges_first, index in ((False, options[0]), (True, options[-1])):
                r = selected(p, edges_first)
                self.assertEqual(r.metadata['clone'], index)
                self.assertEqual(r.source_id, 'sat')
                self.assertEqual(r.predicted_size, r.target.size)
                ys = set(models(r.target, p, 'strict_division', index))
                tags = set(product(xs, range(2)))
                self.assertEqual(recover_count(r, len(ys)), len(xs))
                self.assertEqual({decode_with_tag(r, y) for y in ys}, tags)
                self.assertEqual({encode_with_tag(r, *a) for a in tags}, ys)
                if 0 not in widths:
                    c = [1+int(i == index) for i in range(len(widths))]
                    self.assertEqual(routes.vector(r.target)[:2], cost(p.nvars, widths, c, index is None))

    def test_ternary_cutoff_and_raw_words(self):
        for n in (3, 5, 6, 7):
            p = CNF(n, ((1, -2, 3),))
            self.assertEqual(routes.clique_frontier(p), (None, 0) if n < 6 else (None,))
        p = CNF(3, ((1, 2, 3),))
        for b, dims in ((False, (11, 42, 5)), (True, (12, 36, 4))):
            r = selected(p, b)
            self.assertEqual(routes.vector(r.target), dims)
            ys = {y for y in product((False, True), repeat=dims[0]) if r.target.accepts(y)}
            self.assertEqual(len(ys), 14)
            self.assertEqual(ys, {encode_with_tag(r, x, t) for x in sources(p) for t in range(2)})

    def test_all_ternary_subsets(self):
        signed = tuple(product((1, -1), (2, -2), (3, -3)))
        for mask in range(256):
            p = CNF(3, tuple(c for i, c in enumerate(signed) if mask >> i & 1))
            for edges_first in (False, True):
                r = selected(p, edges_first)
                ys = list(models(r.target, p, 'strict_division', r.metadata['clone']))
                self.assertEqual(len(ys), 2*(8-mask.bit_count()))
                self.assertEqual({decode_with_tag(r, y) for y in ys}, set(product(sources(p), range(2))))

    def test_reject_ambiguous_preferences(self):
        p = CNF(1, ((1,),))
        for t, mode, u in (('clique', 'exact', None), ('clique', 'strict_division', 0),
                           ('vertex-cover', 'strict_division', None)):
            with self.assertRaises(ValueError):
                routes.build(p, t, contract=mode, unit=u, edges_first=True)
        with self.assertRaises(ValueError):
            selected(p, 1)
