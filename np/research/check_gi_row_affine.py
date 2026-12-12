"""Finite transporter checks for the row anchor and affine hypergraph reductions."""

from collections import Counter, defaultdict
from itertools import permutations, product
from random import Random

from np.research.check_gi_row_phase import by_even_row_matchings, even, move


def binary_linear_maps(dimension):
    order = 1 << dimension
    for images in product(range(1, order), repeat=dimension):
        action = subset_sums(images)
        if len(set(action)) == order:
            yield action


def subset_sums(vectors):
    sums = [0]
    for vector in vectors:
        sums.extend(value ^ vector for value in tuple(sums))
    return tuple(sums)


def affine(action, shift):
    return tuple(value ^ shift for value in action)


def translation_data(row):
    order = len(row)
    shifted = [move(row, affine(range(order), shift)) for shift in range(order)]
    kind = min(shifted)
    offsets = {shift for shift, image in enumerate(shifted) if image == kind}
    return kind, offsets


def row_label_match(source, target):
    left = [translation_data(row) for row in source]
    right = [translation_data(row) for row in target]
    kinds = Counter(kind for kind, _ in left)
    if kinds != Counter(kind for kind, _ in right):
        return 'types'
    totals = {0}
    for _, offsets in left + right:
        totals = {old ^ offset for old in totals for offset in offsets}
    if 0 not in totals:
        return 'sum'
    if all(count == 1 for count in kinds.values()):
        destination = {kind: i for i, (kind, _) in enumerate(right)}
        if not even(tuple(destination[kind] for kind, _ in left)):
            return 'orientation'
    return 'match'


def anchored_rows(source, target, linear, anchor):
    """Use explicit small quotient groups only for replay of the coset split."""
    left = Counter(translation_data(row)[0] for row in source)
    right = Counter(translation_data(row)[0] for row in target)
    anchor_type = translation_data(source[anchor])[0]
    images = {g: translation_data(move(anchor_type, g))[0] for g in linear}
    stabilizer = tuple(g for g, kind in images.items() if kind == anchor_type)
    answers = set()
    outcomes = Counter()
    for kind, count in right.items():
        if count != left[anchor_type]:
            continue
        representative = next((g for g, image in images.items() if kind == image), None)
        if representative is None:
            continue
        coset = {tuple(representative[i] for i in g) for g in stabilizer}
        assert coset == {g for g, image in images.items() if image == kind}
        for g in coset:
            verdict = row_label_match(tuple(move(row, g) for row in source), target)
            outcomes[verdict] += 1
            if verdict == 'match':
                answers.add(g)
    return answers, outcomes, len(stabilizer)


def check_row_anchors():
    linear = tuple(binary_linear_maps(3))
    assert len(linear) == 168
    translations = {affine(range(8), shift): shift for shift in range(8)}
    rigid = tuple(range(8))
    hyperplanes = [tuple((point & normal).bit_count() % 2 for point in range(8))
                   for normal in (1, 2, 4)]
    rng = Random(213728)
    cases = 0
    verdicts = Counter()
    for anchor, source in ((0, (rigid, *hyperplanes[:2])), (0, tuple(hyperplanes)),
                           (0, (hyperplanes[0], rigid, rigid))):
        for case in range(12):
            common = rng.choice(linear)
            a, b = rng.choices(range(8), k=2)
            shifts = (a, b, a ^ b ^ (1 if case % 4 == 2 else 0))
            target = [move(row, affine(common, shift)) for row, shift in zip(source, shifts, strict=True)]
            if case % 4 == 1:
                target.reverse()
            elif case % 4 == 3:
                target[0] = (9, *target[0][1:])
            answer, outcomes, stabilizer = anchored_rows(source, target, linear, anchor)
            expected = {g for g in linear if by_even_row_matchings(
                tuple(move(row, g) for row in source), target, translations)}
            assert answer == expected
            assert stabilizer == (1 if source[anchor] == rigid else 24)
            verdicts.update(outcomes)
            cases += 1
    assert set(verdicts) == {'types', 'sum', 'orientation', 'match'}, verdicts
    return cases, verdicts


def character(left, right):
    return -1 if (left & right).bit_count() % 2 else 1


def walsh(colors, palette):
    return tuple(tuple(sum(character(point, direction) for point, entry in enumerate(colors) if entry == color)
                       for color in palette) for direction in range(len(colors)))


def spectral_anchors(spectrum, cap):
    classes = defaultdict(list)
    for direction, coefficients in enumerate(spectrum[1:], 1):
        classes[tuple(map(abs, coefficients))].append(direction)
    chosen = []
    span = {0}
    for directions in sorted(classes.values(), key=lambda ds: (len(ds), tuple(map(abs, spectrum[ds[0]])))):
        if len(chosen) + len(directions) > cap:
            return None
        chosen.extend(directions)
        for direction in directions:
            span |= {old ^ direction for old in span}
        if len(span) == len(spectrum):
            return tuple(chosen)
    return None


def spectral_affine_maps(source, target, cap):
    """Enumerate tiny hypergraph isomorphisms as a test of the reduction."""
    palette = sorted(set(source) | set(target))
    left, right = walsh(source, palette), walsh(target, palette)
    anchors = spectral_anchors(left, cap), spectral_anchors(right, cap)
    if None in anchors:
        return None
    a, b = anchors
    if len(a) != len(b):
        return set()
    sums = subset_sums(a)
    expected = tuple((value == 0, left[value]) for value in sums)
    answers = set()
    for order in permutations(b):
        if any(tuple(map(abs, left[u])) != tuple(map(abs, right[v])) for u, v in zip(a, order, strict=True)):
            continue
        images = subset_sums(order)
        for shift in range(len(source)):
            observed = tuple((value == 0, tuple(character(value, shift) * c for c in right[value]))
                             for value in images)
            if expected != observed:
                continue
            dual = dict(zip(sums, images, strict=True))
            # The induced dual is L^-T. Its transpose maps the target back to the source.
            inverse = tuple(sum(((dual[1 << j] & point).bit_count() % 2) << j
                                for j in range(len(source).bit_length() - 1))
                            for point in range(len(source)))
            direct = tuple(inverse.index(point) for point in range(len(source)))
            answers.add(affine(direct, shift))
    return answers


def check_affine_hypergraphs():
    rng = Random(82531)
    solved = Counter()
    for dimension, pairs in ((2, product(tuple(product(range(2), repeat=4)), repeat=2)),
                             (3, None)):
        order = 1 << dimension
        actions = tuple(affine(linear, shift) for linear in binary_linear_maps(dimension)
                        for shift in range(order))
        if pairs is None:
            inputs = []
            for i in range(120):
                source = tuple(rng.choices(range(4), k=order))
                target = list(move(source, rng.choice(actions)))
                if i % 2:
                    u, v = rng.sample(range(order), 2)
                    target[u], target[v] = target[v], target[u]
                inputs.append((source, tuple(target)))
            pairs = inputs
        for source, target in pairs:
            answer = spectral_affine_maps(source, target, dimension + 2)
            if answer is None:
                solved['inapplicable'] += 1
                continue
            expected = {g for g in actions if move(source, g) == target}
            assert answer == expected, (source, target, answer, expected)
            solved['nonempty' if answer else 'empty'] += 1
    bent = tuple(((point & 3) & (point >> 2)).bit_count() % 2 for point in range(16))
    assert len({tuple(map(abs, row)) for row in walsh(bent, (0, 1))[1:]}) == 1
    assert spectral_affine_maps(bent, bent, 8) is None
    assert set(solved) == {'empty', 'nonempty', 'inapplicable'}, solved
    return solved


if __name__ == '__main__':
    cases, row_verdicts = check_row_anchors()
    print(f'{cases} anchored row instances, {cases * 168} quotient decisions, {dict(row_verdicts)}')
    print(f'affine hypergraph comparisons: {dict(check_affine_hypergraphs())}')
