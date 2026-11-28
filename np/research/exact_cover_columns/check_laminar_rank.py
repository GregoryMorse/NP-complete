"""Count every small witness and independently replay the count-21 bounds."""

from collections import Counter
from itertools import combinations, product
from math import comb, prod

from np.classic import BinaryILP, ExactCover, signed_bits
from np.encodings.rank_encodings import one_constraint_multiple, ranked_cnf, ranked_ilp
from np.optimality.memory import limit_memory, peak_memory
from np.formal.check_indexed_cover import word
from .check import incidence_cases
from .laminar_rank import _cost, analyze, decision_target, encodings


def check_encoding(encoding, count):
    n = encoding.target.nvars
    actual = set()
    for bits in product((False, True), repeat=n):
        if encoding.target.accepts(bits):
            pair = encoding.decode(bits)
            assert encoding.encode(*pair) == bits and pair not in actual
            actual.add(pair)
    assert actual == {(i, tag) for i in range(count) for tag in range(encoding.divisor)}
    return 1 << n


def check_small_covers():
    stats = Counter()
    for p in incidence_cases():
        plan = analyze(p)
        stats['incidence_matrices'] += 1
        if plan is None:
            stats['crossing'] += 1
            continue
        words = list(product((False, True), repeat=len(p.sets)))
        accepted = {bits for bits in words if p.accepts(bits)}
        assert plan.count == len(accepted)
        assert {plan.unrank(i) for i in range(plan.count)} == accepted
        assert all(plan.unrank(plan.rank(w)) == w for w in accepted)
        stats['source_words'] += len(words)
        stats['accepted_sources'] += len(accepted)
        stats['infeasible_profiles'] += not plan.feasible
        for ilp in (False, True):
            assert decision_target(plan, ilp=ilp).accepts(()) == bool(accepted)
            for encoding in encodings(plan, max_active_width=6, ilp=ilp):
                stats['encodings'] += 1
                stats['tagged_encodings'] += encoding.divisor > 1
                stats['target_words'] += check_encoding(encoding, plan.count)
    return dict(stats)


def check_rank_codecs():
    profiles = worlds = 0
    factorizations = [(a, b, c) for a, b, c in product(range(1, 6), repeat=3)]
    for ilp, build in ((False, ranked_cnf), (True, ranked_ilp)):
        for count in range(97):
            for encoding in (build(count), one_constraint_multiple(count, 8, ilp=ilp)):
                if encoding is not None:
                    worlds += check_encoding(encoding, count)
                    profiles += 1
        for factors in factorizations:
            count = prod(factors)
            worlds += check_encoding(build(count, radices=factors), count)
            profiles += 1
    return dict(profiles=profiles, target_words=worlds)


def check_payload_spectra():
    spectra = {}
    for n in range(5, 15):
        tails = [sum(comb(n, i) for i in range(lo, n + 1)) for lo in range(n + 2)]
        assert 21 not in tails
        spectra[n] = tails
    # In the one-row search below payload 16, a two-bit coefficient
    # declaration permits at most seven variables. Signs shift the threshold.
    magnitude_profiles = 0
    for n in range(5, 8):
        for twos in range(n + 1):
            ones = n - twos
            totals = [sum(comb(twos, i) * comb(ones, j)
                          for i in range(twos + 1) for j in range(ones + 1) if 2 * i + j <= bound)
                      for bound in range(n + twos + 1)]
            assert 21 not in totals
            magnitude_profiles += 1
    # Exhaust the two-bit one-row magnitude and RHS profiles up to 20
    # variables. Beyond 20 the attained 20-variable one-bit RHS dominates.
    frontier = []
    for n in range(5, 21):
        width = None
        for twos in range(n + 1):
            ones = n - twos
            weights = [0] * (n + twos + 1)
            for i, j in product(range(twos + 1), range(ones + 1)):
                weights[2 * i + j] += comb(twos, i) * comb(ones, j)
            running = 0
            for cutoff, multiplicity in enumerate(weights):
                running += multiplicity
                if running == 21:
                    for negative_ones in range(ones + 1):
                        if twos == 0 and negative_ones == ones:
                            continue  # All -1 belongs to the one-bit coefficient class.
                        bound = cutoff - 2 * twos - negative_ones
                        candidate = signed_bits((bound,))
                        width = candidate if width is None else min(width, candidate)
                if running > 21:
                    break
        if width is not None and (not frontier or width < frontier[-1][1]):
            frontier.append((n, width))
    assert frontier == [(10, 4), (20, 1)]
    return dict(unit_coefficient_profiles=len(spectra), two_bit_profiles=magnitude_profiles,
                two_bit_frontier=frontier)


def check_short_cutoff_census():
    """Compare the proof's four-slot recurrence with independent binomial counts."""
    profiles = short_cutoffs = matching_counts = 0
    for n in range(6, 21):
        for twos in range(n + 1):
            ones = n - twos
            weights = (1,) * ones + (2,) * twos
            census = [1] * 4
            for weight in weights:
                census = [census[c] + (census[c - weight] if c >= weight else 0)
                          for c in range(4)]
            exact = [0] * (ones + 2 * twos + 1)
            for i, j in product(range(twos + 1), range(ones + 1)):
                exact[2 * i + j] += comb(twos, i) * comb(ones, j)
            running = 0
            for cutoff, coefficient in enumerate(exact):
                running += coefficient
                if cutoff < 4:
                    assert census[cutoff] == running
                    short_cutoffs += 1
                else:
                    assert running >= 22
                if running == 21:
                    matching_counts += 1
                    if n < 20:
                        assert n >= 10 and cutoff - 2 * twos <= -5
            profiles += 1
    return dict(profiles=profiles, short_cutoffs=short_cutoffs, count_21=matching_counts)


def check_active_columns():
    """Check the support count against projected ordinary model inventories."""
    profiles = worlds = 0
    for n in range(4):
        words = tuple(product((False, True), repeat=n))
        row_choices = tuple(product(product((-1, 0, 1), repeat=n), (-1, 0, 1)))
        for m in range(3):
            for rows in combinations(row_choices, m):
                active = tuple(i for i in range(n) if any(a[i] for a, _ in rows))
                coefficients = tuple(a for a, _ in rows)
                rhs = tuple(b for _, b in rows)
                fields = (signed_bits(v for row in coefficients for v in row), signed_bits(rhs))
                target = BinaryILP(n, coefficients, rhs, *fields)
                reduced = tuple(tuple(row[i] for i in active) for row in coefficients)
                projected = BinaryILP(len(active), reduced, rhs, *fields)
                observed = Counter(tuple(w[i] for i in active) for w in words if target.accepts(w))
                copies = 1 << (n - len(active))
                expected = {w: copies for w in product((False, True), repeat=len(active)) if projected.accepts(w)}
                assert observed == expected
                before, after = target.parameters, projected.parameters
                assert before['m'] == after['m'] and before['nnz'] == after['nnz']
                assert after['integer_payload_bits'] <= before['integer_payload_bits']
                if m and len(active) < n:
                    assert after['integer_payload_bits'] < before['integer_payload_bits']
                if sum(observed.values()) % 2:
                    assert len(active) == n <= target.parameters['nnz']
                profiles += 1
                worlds += len(words)
    base = ranked_ilp(21, radices=(3, 7)).target
    padded = BinaryILP(6, tuple(row + (0,) for row in base.matrix), base.rhs, 1, 1)
    assert padded.parameters['nnz'] == 5
    padded_count = sum(padded.accepts(w) for w in product((False, True), repeat=6))
    assert padded_count == 42 and padded.parameters['integer_payload_bits'] == 14
    assert base.parameters['integer_payload_bits'] == 12
    return dict(profiles=profiles, source_worlds=worlds, padded_models=padded_count, projected_models=21,
                padded_payload=14, projected_payload=12)


def check_signed_rows():
    """Compare the sign-shifted count formula with the original signed sum."""
    profiles = worlds = 0
    for n in range(5):
        words = tuple(product((False, True), repeat=n))
        for weights in product((-2, -1, 0, 1), repeat=n):
            amounts = tuple(sum(a * bit for a, bit in zip(weights, w)) for w in words)
            zeros = weights.count(0)
            twos = weights.count(-2)
            ones = n - zeros - twos
            shift = -sum(w for w in weights if w < 0)
            for rhs in range(-2 * n - 1, n + 2):
                cutoff = rhs + shift
                signed_count = sum(amount <= rhs for amount in amounts)
                normalized = (1 << zeros) * sum(
                    comb(twos, i) * comb(ones, j) for i in range(twos + 1) for j in range(ones + 1)
                    if 2 * i + j <= cutoff
                )
                assert signed_count == normalized
                assert zeros == 0 or signed_count % 2 == 0
                profiles += 1
                worlds += len(words)
    return dict(profiles=profiles, signed_world_checks=worlds)


def selected_large_row(target):
    """Independent complete model list for the two 20-variable layouts."""
    coefficients, = target.matrix
    if coefficients == (-1,) * 20:
        masks = ((1 << 20) - 1,) + tuple(((1 << 20) - 1) ^ (1 << i) for i in range(20))
    else:
        assert coefficients == (-1,) + (1,) * 19
        masks = (0, 1) + tuple(1 | (1 << i) for i in range(1, 20))
    return {word(20, mask) for mask in masks}


def check_binary_clause_spectra():
    checked = 0
    for n in (5, 6):
        full = (1 << (1 << n)) - 1
        pos = [sum(1 << i for i in range(1 << n) if i & (1 << j)) for j in range(n)]
        rejected = [a & b for i, j in combinations(range(n), 2)
                    for a, b in product((pos[i], full ^ pos[i]), (pos[j], full ^ pos[j]))]
        assert len(rejected) == len(set(rejected))
        bound = 12 if n == 5 else 24
        assert min((a | b).bit_count() for a, b in combinations(rejected, 2)) == bound
        if n == 6:
            for a, b, c in combinations(rejected, 3):
                assert 64 - (a | b | c).bit_count() not in (21, 42, 63)
                checked += 1
    return dict(six_variable_binary_clause_triples=checked)


def check_twenty_one():
    p = ExactCover(2, ((0,),) * 3 + ((1,),) * 7)
    plan = analyze(p)
    witnesses = {w for w in product((False, True), repeat=10) if p.accepts(w)}
    assert plan.count == len(witnesses) == 21
    expected = (
        {(1, (5, 2, 5, 3)), (1, (6, 4, 8, 2)), (3, (6, 1, 6, 6))},
        {(1, (5, 2, 5, 1, 1, 12)), (1, (5, 1, 5, 3, 1, 16)),
         (1, (10, 1, 10, 2, 4, 24)), (1, (20, 1, 20, 2, 1, 41)),
         (1, (20, 1, 20, 1, 6, 26)), (3, (6, 1, 6, 1, 1, 7))},
    )
    for ilp in (False, True):
        assert not any(code.divisor > 1 for code in encodings(plan, max_active_width=5, ilp=ilp))
        portfolio = encodings(plan, max_active_width=6, ilp=ilp)
        assert {(encoding.divisor, _cost(encoding.target, ilp)) for encoding in portfolio} == expected[ilp]
        for encoding in portfolio:
            if encoding.target.nvars <= 10:
                check_encoding(encoding, plan.count)
            else:
                models = selected_large_row(encoding.target)
                assert {encoding.encode(i) for i in range(21)} == models
                assert {encoding.decode(w) for w in models} == {(i, 0) for i in range(21)}
            images = set()
            for witness in witnesses:
                for tag in range(encoding.divisor):
                    image = encoding.encode(plan.rank(witness), tag)
                    ordinal, recovered_tag = encoding.decode(image)
                    assert plan.unrank(ordinal) == witness and recovered_tag == tag
                    images.add(image)
            assert len(images) == 21 * encoding.divisor
            if encoding.divisor > 1:
                assert len(images) > len(witnesses)
    return dict(source_models=21, strict_models=63, divisor=3, exact_payload=12, one_row_exact_payload=16,
                strict_payload=7)


def check_boundaries():
    universe = (1 << 512) - 1
    missing = analyze(ExactCover(universe, ((0, universe - 1), ())))
    assert missing is not None and missing.count == 0
    for ilp in (False, True):
        only, = encodings(missing, max_active_width=64, ilp=ilp)
        assert only.target.nvars == 0 and not only.target.accepts(())
    free = analyze(ExactCover(0, ((),) * 150))
    assert free.count == 1 << 150
    for index in (0, 17, 1 << 140, (1 << 150) - 1):
        assert free.rank(word(150, index)) == index == free.rank(free.unrank(index))
    chain = analyze(ExactCover(3, ((0, 1, 2), (0, 1), (0,), ())))
    assert chain.blocks == ((0,),) and chain.fixed_zero == (1, 2) and chain.free == (3,) and chain.count == 2
    split = analyze(ExactCover(3, ((0, 1), (0, 2))))
    assert split is not None and not split.feasible


def main():
    limit_memory(90)
    check_boundaries()
    print('Laminar incidence replay', check_small_covers(), flush=True)
    print('Rank codec replay', check_rank_codecs(), flush=True)
    print('Exact ILP lower-bound spectra', check_payload_spectra(), flush=True)
    print('Short-cutoff ILP spectrum', check_short_cutoff_census(), flush=True)
    print('Active ILP columns', check_active_columns(), flush=True)
    print('Signed row normalization', check_signed_rows(), flush=True)
    print('Binary clause spectra', check_binary_clause_spectra(), flush=True)
    print('Count 21', check_twenty_one(), flush=True)
    print('Peak bytes', peak_memory(), flush=True)


if __name__ == '__main__':
    main()
