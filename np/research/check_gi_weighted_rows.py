"""Exhaustive small comparisons of the physical and weighted row sums."""

from collections import Counter, defaultdict
from functools import reduce
from itertools import permutations, product, repeat
from math import gcd
from operator import xor
from random import Random

from np.research.check_gi_row_affine import affine, binary_linear_maps
from np.research.check_gi_row_phase import even, move


def shift_images(left, right, action, translations):
    transformed = move(left, action)
    return {label for label, shift in translations.items() if move(transformed, shift) == right}


def sumsets(left, right, add):
    return {add(a, b) for a, b in product(left, right)}


def original_sums(source, target, action, translations, add):
    layout = [[shift_images(x, y, action, translations) for y in target] for x in source]
    answer = set()
    for order in permutations(range(len(source))):
        if even(order):
            possible = {0}
            for i, j in enumerate(order):
                possible = sumsets(possible, layout[i][j], add)
                if not possible:
                    break
            answer.update(possible)
    return answer


def compress(rows, translations, add):
    entries = defaultdict(list)
    for row in rows:
        representative = min(move(row, shift) for shift in translations.values())
        offset = next(label for label, shift in translations.items() if move(representative, shift) == row)
        entries[representative].append(offset)
    return tuple(
        (len(offsets), word, reduce(add, offsets, 0))
        for word, offsets in entries.items()
    )


def compressed_sums(source, target, action, translations, add, *, policy='pairs'):
    source = compress(source, translations, add)
    target = compress(target, translations, add)
    if Counter(row[0] for row in source) != Counter(row[0] for row in target):
        return set()
    answer = set()
    parity_required = all(weight == 1 for weight, *_ in source)
    for order in permutations(range(len(source))):
        if parity_required and not even(order):
            continue
        possible = {0}
        for (weight, x, offset_x), j in zip(source, order, strict=True):
            weight_target, y, offset_y = target[j]
            if weight != weight_target:
                possible = set()
                break
            invertible = policy == 'invertible' and gcd(weight, len(translations)) == 1
            exponent = pow(weight, -1, len(translations)) if invertible else 1
            u = move(x, translations[reduce(add, repeat(offset_x, exponent), 0)])
            v = move(y, translations[reduce(add, repeat(offset_y, exponent), 0)])
            shifted = shift_images(u, v, action, translations)
            if policy != 'unsafe' and not invertible:
                plain = shift_images(x, y, action, translations)
                weighted = {reduce(add, repeat(a, weight - 1), 0) for a in plain}
                contributions = sumsets(weighted, shifted, add)
            else:
                contributions = {reduce(add, repeat(a, weight), 0) for a in shifted}
            possible = sumsets(possible, contributions, add)
            if not possible:
                break
        answer.update(possible)
    return answer


def check_cases(cases, actions, translations, add):
    count = Counter()
    for source, target in cases:
        distinct = len(compress(source, translations, add))
        count['repeated_type_instances'] += distinct < len(source)
        count['smaller_carriers'] += 2 * distinct < len(source)
        for action in actions:
            original = original_sums(source, target, action, translations, add)
            compressed = compressed_sums(source, target, action, translations, add)
            assert original == compressed, (source, target, action, original, compressed)
            assert original == compressed_sums(source, target, action, translations, add, policy='invertible')
            # Compare every possible correction budget, including nonzero lift offsets.
            count['offset_acceptances'] += len(original)
            count['offset_rejections'] += len(translations) - len(original)
            count['common_actions'] += 1
    return count


def examples(n, actions, translations, rng, cases):
    for case in range(cases):
        types = [tuple(rng.choices(range(3), k=n)) for _ in range(3)]
        if case % 2:
            types[0] = tuple(x % 2 for x in range(n))
        if case % 7 == 0:
            indices = (0, 0, 0, 0, 1, 1)
        elif case % 3:
            indices = (0, 0, 1, 2)
        else:
            indices = (0, 1, 2)
        source = tuple(move(types[t], rng.choice(translations)) for t in indices)
        action = rng.choice(actions)
        target = [move(move(row, action), rng.choice(translations)) for row in source]
        rng.shuffle(target)
        if case % 5 == 0:
            target[0] = (3, *target[0][1:])
        yield source, tuple(target)


def check_weighted_generators(weights, pivot):
    eta = {1: 0, -1: 1}
    inverse = pow(weights[pivot], -1, 4)
    generators = [(-1, tuple(inverse if j == pivot else 0 for j in range(len(weights))))]
    for j in range(len(weights)):
        if j == pivot:
            continue
        labels = [0] * len(weights)
        labels[j] = 1
        labels[pivot] = -inverse * weights[j] % 4
        generators.append((1, tuple(labels)))
    queue = [(1, (0,) * len(weights))]
    visited = set(queue)
    for sign, labels in queue:
        for nxt_sign, nxt_labels in generators:
            following = (sign * nxt_sign, tuple((nxt_sign * a + b) % 4
                                               for a, b in zip(labels, nxt_labels, strict=True)))
            if following not in visited:
                visited.add(following)
                queue.append(following)
    entire = {
        (sign, labels)
        for sign in eta for labels in product(range(4), repeat=len(weights))
        if sum(d * a for d, a in zip(weights, labels, strict=True)) % 4 == eta[sign]
    }
    assert visited == entire
    return len(visited)


def main():
    rng = Random(93371)
    cyclic = {a: tuple((x + a) % 4 for x in range(4)) for a in range(4)}
    sign = (cyclic[0], tuple(-x % 4 for x in range(4)))

    def mod_four(a, b):
        return (a + b) % 4

    repeated = ((0, 1, 0, 1),) * 2
    assert original_sums(repeated, repeated, sign[1], cyclic, mod_four) == {0, 2}
    assert compressed_sums(repeated, repeated, sign[1], cyclic, mod_four) == {0, 2}
    assert compressed_sums(repeated, repeated, sign[1], cyclic, mod_four, policy='unsafe') == {0}
    rigid = ((0, 1, 2, 3), (0, 1, 3, 2))
    odd_source = (rigid[0],) * 3
    odd_target = (*odd_source[:2], move(rigid[0], cyclic[1]))
    assert original_sums(odd_source, odd_target, sign[0], cyclic, mod_four) == {1}
    assert compressed_sums(odd_source, odd_target, sign[0], cyclic, mod_four, policy='invertible') == {1}
    assert compressed_sums(odd_source, odd_target, sign[0], cyclic, mod_four, policy='unsafe') == {3}
    assert original_sums(rigid, rigid[::-1], sign[0], cyclic, mod_four) == set()
    assert compressed_sums(rigid, rigid[::-1], sign[0], cyclic, mod_four) == set()
    outcome = check_cases(examples(4, sign, tuple(cyclic.values()), rng, 80), sign, cyclic, mod_four)

    linear = tuple(binary_linear_maps(3))
    translations = {a: affine(range(8), a) for a in range(8)}
    outcome.update(check_cases(examples(8, linear, tuple(translations.values()), rng, 32),
                               linear, translations, xor))
    assert outcome['common_actions'] == 5536
    assert outcome['offset_acceptances'] and outcome['offset_rejections']
    assert outcome['smaller_carriers']
    outcome['generated_group_elements'] = check_weighted_generators((3, 1, 0, 1), 1)
    assert outcome['generated_group_elements'] == check_weighted_generators((3, 1, 0, 1), 0)
    assert check_weighted_generators((3, 3, 3), 0) == 32
    print(dict(sorted(outcome.items())))


if __name__ == '__main__':
    main()
