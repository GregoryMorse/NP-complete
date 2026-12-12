"""Compare the verified CNF selector with the Python rank-encoding menu."""

import json
from math import prod
from types import SimpleNamespace

from np.classic import ExactCover
from np.encodings.rank_encodings import one_constraint_multiple, ranked_cnf
from np.research.exact_cover_columns.laminar_rank import analyze, encodings


def word_mask(word):
    return sum(1 << i for i, bit in enumerate(word) if bit)


def metric_vector(target):
    params = target.parameters
    return [params[name] for name in ('n', 'm', 'L', 'k')]


def samples(count):
    return [rank for rank in (0, count // 2, count - 1) if 0 <= rank < count]


def view(encoding, plan=None):
    count, factor = encoding.source_count, encoding.divisor
    ranks = samples(count) if plan is None else range(count)
    tags = samples(factor) if plan is None and factor > 1 else range(factor)
    checked = []
    for rank in ranks:
        for tag in tags:
            target = encoding.encode(rank, tag)
            inverse, recovered = encoding.decode(target)
            assert (inverse, recovered) == (rank, tag)
            if plan is None:
                checked.append([rank, tag, word_mask(target), inverse, recovered])
            else:
                checked.append([rank, tag, word_mask(plan.unrank(rank)), word_mask(target),
                                word_mask(plan.unrank(inverse)), recovered])
    target = encoding.target
    if plan is not None:
        accepted = {mask for mask in range(1 << target.nvars)
                    if target.accepts(tuple(bool(mask & (1 << i)) for i in range(target.nvars)))}
        assert accepted == {record[3] for record in checked} and len(accepted) == count * factor
    return dict(factor=factor, variables=target.nvars, clauses=[list(row) for row in target.clauses],
                size=metric_vector(target), round_trips=checked)


def residue_cases():
    for count in range(129):
        for budget in range(11):
            yield count, budget
    yield 21 << 150, 5
    yield 21 << 150, 6
    yield ((1 << 80) - 1) << 100, 10
    yield (1 << 80) + 3, 24


def expected_residue(count, budget):
    if count <= 1:
        return None
    free = (count & -count).bit_length() - 1
    odd = count >> free
    if not odd & (odd + 1):
        return None
    exponent = next((h for h in range(1, budget + 1) if pow(2, h, odd) == 1), None)
    if exponent is None:
        return None
    return [free, odd, exponent, ((1 << exponent) - 1) // odd]


def menu_cases():
    for count in range(1, 129):
        for budget in (0, 6, 9):
            yield (count,), budget
    for radices in ((), (3, 7), (7, 3), (1, 21, 1), (3, 1, 7), (21, 1 << 150)):
        for budget in (5, 6, 7):
            yield radices, budget


def native_cases():
    yield 0, (), 6
    yield 1, (), 6
    yield 2, ((0,), (0, 1), (1,)), 6
    yield 2, ((0, 1), (1,), (), (0, 1)), 6
    yield 2, ((0,),) * 3 + ((1,),) * 7, 5
    yield 2, ((0,),) * 3 + ((1,),) * 7, 6
    yield 2, ((0,),) * 7 + ((1,),) * 3, 6
    yield (1 << 512) + 1, ((0,), (1,), ()), 6


def replay_portfolio(output):
    lines = iter(output.splitlines())
    checked = dict(residue_profiles=0, residue_hits=0, selector_profiles=0, selector_rank_round_trips=0,
                   suppressed_tagged_controls=0, native_portfolios=0, native_selector_exact_round_trips=0,
                   native_selector_tagged_round_trips=0)
    for count, budget in residue_cases():
        expected = expected_residue(count, budget)
        candidate = one_constraint_multiple(count, budget)
        assert json.loads(next(lines)) == expected
        if expected is None:
            assert candidate is None
        else:
            free, odd, active, factor = expected
            assert count == odd << free and factor > 1 and candidate.divisor == factor
            assert metric_vector(candidate.target) == [free + active, 1, active, active]
            checked['residue_hits'] += 1
        checked['residue_profiles'] += 1
    for radices, budget in menu_cases():
        count = prod(radices)
        expected = [view(choice) for choice in encodings(SimpleNamespace(count=count, radices=radices),
                                                         max_active_width=budget)]
        if count == 21:
            exact = {tuple(choice['size']) for choice in expected if choice['factor'] == 1}
            assert exact == {(5, 2, 5, 3), (6, 4, 8, 2)}
            assert [choice['factor'] for choice in expected if choice['factor'] > 1] == ([3] if budget >= 6 else [])
        assert json.loads(next(lines)) == expected
        checked['selector_profiles'] += 1
        checked['selector_rank_round_trips'] += sum(len(choice['round_trips']) for choice in expected)
    assert json.loads(next(lines)) == [view(ranked_cnf(3))]
    assert all(a <= b for a, b in zip(metric_vector(ranked_cnf(3).target), metric_vector(ranked_cnf(6).target)))
    checked['suppressed_tagged_controls'] += 1
    for elements, rows, budget in native_cases():
        instance = ExactCover(elements, rows)
        plan = analyze(instance)
        actual = json.loads(next(lines))
        checked['native_portfolios'] += 1
        if plan is None:
            assert actual is None
        else:
            for rank in range(plan.count):
                assert instance.accepts(plan.unrank(rank))
            expected = [view(choice, plan) for choice in encodings(plan, max_active_width=budget)]
            assert actual == expected
            for choice in expected:
                path = 'exact' if choice['factor'] == 1 else 'tagged'
                checked[f'native_selector_{path}_round_trips'] += len(choice['round_trips'])
    assert next(lines, None) is None
    return checked
