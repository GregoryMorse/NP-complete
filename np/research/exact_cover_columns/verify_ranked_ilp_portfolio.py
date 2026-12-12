"""Replay the Lean binary ILP product encoder and portfolio against Python."""

import json
from itertools import product
from math import prod
from pathlib import Path
from types import SimpleNamespace

from np.classic import ExactCover, ilp_models
from np.encodings.rank_encodings import ranked_ilp
from np.research.exact_cover_columns.laminar_rank import analyze, encodings
from np.research.exact_cover_columns.replay_ranked_portfolio import native_cases, samples, word_mask
from np.research.exact_cover_columns.verify_ranked_ilp import (
    MODULES, ROOT, SOURCES, data, signed_accepts, size_formula, verify, word_of,
)


def product_cases():
    yield ()
    yield from product(range(1, 10), repeat=2)
    yield 8, 1, 3, 5
    yield 1, 6, 14, 1


def menu_cases():
    yield from (((count,), budget) for count, budget in product(range(1, 129), (0, 6, 9)))
    for radices in ((), (3, 7), (7, 3), (1, 21, 1), (3, 1, 7), (21, 1 << 150), (1, 6, 14, 1), (8, 1, 3, 5)):
        for budget in (5, 6, 7):
            yield radices, budget


def product_size(radices):
    fields = [size_formula(radix) for radix in radices]
    n, m, nnz = (sum(field[i] for field in fields) for i in range(3))
    coefficient = max((field[3] for field in fields), default=1)
    return [n, m, nnz, coefficient, 1, n * m * coefficient + m]


def ref_view(encoding, plan=None):
    target, count, factor = encoding.target, encoding.source_count, encoding.divisor
    ranks = samples(count) if plan is None else range(count)
    tags = (samples(factor) if factor > 1 else [0]) if plan is None else range(factor)
    trips = []
    for r, tag in product(ranks, tags):
        word = encoding.encode(r, tag)
        assert signed_accepts(target, word)
        a, t = encoding.decode(word)
        assert (a, t) == (r, tag)
        if plan is None:
            trips.append([r, tag, word_mask(word), a, t])
        else:
            trips.append([r, tag, word_mask(plan.unrank(r)), word_mask(word), word_mask(plan.unrank(a)), t])
    if plan is not None:
        accepted = {word_mask(word) for word in ilp_models(target)}
        assert accepted == {trip[3] for trip in trips}
        assert len(accepted) == count * factor
    return dict(data(target), factor=factor, round_trips=trips)


def replay(output):
    lines = iter(output.splitlines())
    checked = dict(complete_products=0, product_worlds=0, product_round_trips=0,
                   selector_profiles=0, selector_rank_round_trips=0, suppressed_tagged_controls=0,
                   native_portfolios=0, native_exact_round_trips=0, native_tagged_round_trips=0,
                   strict_count_21_controls=0)
    for radices in product_cases():
        encoding = ranked_ilp(prod(radices), radices=radices)
        target = encoding.target
        observed = json.loads(next(lines))
        assert observed['size'] == product_size(radices)
        assert {k: observed[k] for k in data(target)} == data(target) and observed['factor'] == 1
        worlds = []
        for mask in range(1 << target.nvars):
            word = word_of(mask, target.nvars)
            assert target.accepts(word) == signed_accepts(target, word)
            if target.accepts(word):
                ordinal, tag = encoding.decode(word)
                assert tag == 0 and encoding.encode(ordinal) == word
                worlds.append([mask, ordinal, word_mask(encoding.encode(ordinal))])
            else:
                worlds.append([mask])
        assert observed['round_trips'] == worlds
        assert {w[1] for w in worlds if len(w) > 1} == set(range(prod(radices)))
        checked['complete_products'] += 1
        checked['product_worlds'] += len(worlds)
        checked['product_round_trips'] += prod(radices)
    for radices, budget in menu_cases():
        count = prod(radices)
        encodings_for_case = encodings(SimpleNamespace(count=count, radices=radices),
                                       max_active_width=budget, ilp=True)
        expected = [ref_view(choice) for choice in encodings_for_case]
        if count == 21:
            assert {tuple(choice['size']) for choice in expected if choice['factor'] == 1} == {
                (5, 2, 5, 1, 1, 12), (5, 1, 5, 3, 1, 16), (10, 1, 10, 2, 4, 24),
                (20, 1, 20, 2, 1, 41), (20, 1, 20, 1, 6, 26),
            }
            tagged = [choice for choice in expected if choice['factor'] > 1]
            assert [choice['factor'] for choice in tagged] == ([3] if budget >= 6 else [])
            if tagged:
                assert tagged[0]['size'] == [6, 1, 6, 1, 1, 7]
                checked['strict_count_21_controls'] += 1
        assert json.loads(next(lines)) == expected
        checked['selector_profiles'] += 1
        checked['selector_rank_round_trips'] += sum(len(choice['round_trips']) for choice in expected)
    assert json.loads(next(lines)) == [ref_view(ranked_ilp(3))]
    assert all(a <= b for a, b in zip(data(ranked_ilp(3).target)['size'], data(ranked_ilp(6).target)['size']))
    checked['suppressed_tagged_controls'] += 1
    for elements, rows, budget in native_cases():
        source = ExactCover(elements, rows)
        plan = analyze(source)
        observed = json.loads(next(lines))
        checked['native_portfolios'] += 1
        if plan is None:
            assert observed is None
            continue
        assert all(source.accepts(plan.unrank(r)) for r in range(plan.count))
        expected = [ref_view(choice, plan) for choice in encodings(plan, max_active_width=budget, ilp=True)]
        assert observed == expected
        for choice in expected:
            kind = 'tagged' if choice['factor'] > 1 else 'exact'
            checked[f'native_{kind}_round_trips'] += len(choice['round_trips'])
    assert next(lines, None) is None
    return checked


def main():
    menu_modules = ('DisjointILP', 'RankedProductILP', 'RankedILPPortfolio', 'RankedILPWitnessTable',
                    'RankedILPMenu', 'LaminarILPPortfolio', 'LaminarProductCNF')
    names = (*MODULES, *menu_modules, 'Count21ILPOptima', 'FiniteRouteFrontier')
    verify(
        names=names, fixture=SOURCES / 'RankedILPMenuFixtures.lean',
        output=ROOT / 'results/exact-cover-ranked-ilp-portfolio-lean.json',
        replay_fn=replay, tracked_extra=(Path(__file__),),
    )


if __name__ == '__main__':
    main()
