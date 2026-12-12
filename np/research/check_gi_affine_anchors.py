"""Replay signed affine anchors against complete small transporter sets."""

from collections import Counter, defaultdict
from itertools import permutations, product
from random import Random

from np.research.check_gi_row_affine import affine, binary_linear_maps, row_label_match, walsh
from np.research.check_gi_row_phase import by_even_row_matchings, move


def signed_row_signatures(rows, palette):
    spectra = [walsh(row, palette) for row in rows]
    return tuple(
        tuple(sorted(min(vector, tuple(-value for value in vector)) for vector in coefficients))
        for coefficients in zip(*spectra, strict=True)
    )


def dual_action(action):
    """Return the inverse-transpose action of the linear part."""
    origin = action[0]
    basis = tuple(action[1 << bit] ^ origin for bit in range(len(action).bit_length() - 1))
    inverse = [0] * len(action)
    for form in range(len(action)):
        pullback = sum(((form & vector).bit_count() % 2) << bit for bit, vector in enumerate(basis))
        inverse[pullback] = form
    return tuple(inverse)


def span(forms):
    result = {0}
    for form in forms:
        result |= {point ^ form for point in result}
    return result


def anchor_slices(source, target, actions):
    """Materialize tiny cosets to check the rank restriction and index bound."""
    palette = sorted({value for row in source + target for value in row})
    left = signed_row_signatures(source, palette)
    right = signed_row_signatures(target, palette)
    counts = Counter(left[1:])
    if counts != Counter(right[1:]):
        return (), None
    prescribed = {
        form: right.index(signature, 1)
        for form, signature in enumerate(left[1:], 1) if counts[signature] == 1
    }
    codimension = len(left).bit_length() - len(span(prescribed)).bit_length()
    target_space = span(prescribed.values())
    residues = tuple(min(form ^ vector for vector in target_space) for form in range(len(right)))
    slices = defaultdict(set)
    for action in actions:
        dual = dual_action(action)
        if all(dual[form] == image for form, image in prescribed.items()):
            slices[tuple(residues[image] for image in dual)].add(action)
    assert len(slices) <= 1 << (codimension * codimension)
    # Nonempty slices all have the same size, a power of two.
    sizes = {len(actions) for actions in slices.values()}
    assert len(sizes) <= 1
    assert all(size & (size - 1) == 0 for size in sizes)
    return tuple(slices.values()), codimension


def test_spectra():
    # Co-labeled phases distinguish frequencies with identical absolute spectra.
    projection = tuple(point & 3 for point in range(16))
    spectrum = walsh(projection, range(4))
    assert len({tuple(map(abs, vector)) for vector in spectrum[1:4]}) == 1
    signatures = signed_row_signatures((projection,), range(4))
    assert len(set(signatures[1:4])) == 3
    assert len(set(signatures[4:])) == 1

    bent = tuple(((point & 3) & (point >> 2)).bit_count() % 2 for point in range(16))
    assert len(set(signed_row_signatures((bent,), (0, 1))[1:])) == 1
    assert anchor_slices((bent,), (bent,), (tuple(range(16)),))[1] == 4

    rng = Random(9669)
    actions = tuple(binary_linear_maps(3))
    for _ in range(128):
        source = tuple(tuple(rng.choices(range(4), k=8)) for _ in range(3))
        linear = rng.choice(actions)
        target = tuple(move(row, affine(linear, rng.randrange(8))) for row in reversed(source))
        left = signed_row_signatures(source, range(4))
        right = signed_row_signatures(target, range(4))
        assert left == tuple(right[form] for form in dual_action(linear))
    return 128


def expanded_rows(rows):
    size = len(rows[0])
    return Counter(move(row, affine(range(size), shift)) for row in rows for shift in range(size))


def test_rows():
    rng = Random(48821)
    linear = tuple(binary_linear_maps(3))
    translations = {affine(range(8), shift): shift for shift in range(8)}
    forms = tuple(tuple((point & form).bit_count() % 2 for point in range(8)) for form in (1, 2, 4))
    rigid = tuple(range(8))
    verdicts, codimensions = Counter(), Counter()
    cases = 0
    rigid_rows = tuple(tuple(color + 8 * row for color in rigid) for row in range(3))
    for source in ((rigid, *forms[:2]), forms, (forms[0], forms[1], forms[1]), rigid_rows):
        for case in range(16):
            common = rng.choice(linear)
            a, b = rng.choices(range(8), k=2)
            shifts = (a, b, a ^ b ^ (1 if case % 4 == 2 else 0))
            target = [move(row, affine(common, shift)) for row, shift in zip(source, shifts, strict=True)]
            if case % 4 == 1:
                target.reverse()
            elif case % 4 == 3:
                target[0] = (9, *target[0][1:])
            target = tuple(target)
            slices, codimension = anchor_slices(source, target, linear)
            codimensions[codimension] += 1
            expected = {g for g in linear if by_even_row_matchings(
                tuple(move(row, g) for row in source), target, translations)}
            answers = set()
            target_edges = expanded_rows(target)
            for group_slice in slices:
                for g in group_slice:
                    image = tuple(move(row, g) for row in source)
                    result = row_label_match(image, target)
                    assert (expanded_rows(image) == target_edges) == (result != 'types')
                    verdicts[result] += 1
                    if result == 'match':
                        answers.add(g)
            assert answers == expected
            cases += 1
    assert {'sum', 'orientation', 'match'} <= verdicts.keys(), verdicts
    assert 0 in codimensions and 1 in codimensions and None in codimensions, codimensions
    return cases, verdicts, codimensions


def block_profiles(rows):
    return tuple(sorted(Counter(row).items()) for row in rows)


def test_coupled_blocks():
    rng = Random(100912)
    # The physical kernel is one S_5 acting diagonally, with no independent local adjustments.
    quotient = tuple(affine(linear, shift) for linear in binary_linear_maps(2) for shift in range(4))
    local = tuple(permutations(range(5)))
    answers = Counter()
    base = ((1, 0, 0, 0, 0), (1, 0, 0, 0, 0), (2, 0, 0, 0, 0), (2, 0, 0, 0, 0))
    for case in range(32):
        source = base if case % 2 == 0 else tuple(tuple(rng.choices(range(3), k=5)) for _ in range(4))
        p, q = rng.choice(quotient), rng.choice(local)
        target = list(move(tuple(move(row, q) for row in source), p))
        if case % 4 == 0:
            marker = q[0]
            new_position = (marker + 1) % len(q)
            relabeling = list(range(len(q)))
            relabeling[marker], relabeling[new_position] = new_position, marker
            target[p[0]] = move(target[p[0]], relabeling)
        elif case % 4 == 3:
            target[0] = (3, *target[0][1:])
        target = tuple(target)
        slices, _ = anchor_slices((block_profiles(source),), (block_profiles(target),), quotient)
        computed = set()
        for group_slice in slices:
            permitted = set(product(group_slice, local))
            for block, row in enumerate(source):
                permitted = {(p, q) for p, q in permitted if move(row, q) == target[p[block]]}
            computed.update(permitted)
        expected = {(p, q) for p, q in product(quotient, local)
                    if move(tuple(move(row, q) for row in source), p) == target}
        assert computed == expected
        if case % 4 == 0:
            assert not expected
            assert move(block_profiles(source), p) == block_profiles(target)
        answers['nonempty' if expected else 'empty'] += 1
    assert answers['nonempty'] and answers['empty']
    return answers, len(quotient) * len(local)


if __name__ == '__main__':
    print(f'{test_spectra()} signed spectral covariance checks plus projection and bent fixtures')
    cases, row_verdicts, coranks = test_rows()
    print(f'{cases} complete row transporters, {dict(row_verdicts)}, anchor coranks {dict(coranks)}')
    block_answers, group_order = test_coupled_blocks()
    print(f'Coupled block transporters in groups of order {group_order}: {dict(block_answers)}')
