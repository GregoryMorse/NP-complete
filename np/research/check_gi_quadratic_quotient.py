"""Replay quadratic affine normal forms and full stabilizer generators."""

from itertools import product

from np.research.check_gi_row_affine import affine, binary_linear_maps
from np.research.check_gi_row_phase import move


def quadratic(point, rank):
    return sum((point >> i & 1) & (point >> (i + 1) & 1) for i in range(0, rank, 2)) % 2


def polar(left, right, rank):
    return quadratic(left ^ right, rank) ^ quadratic(left, rank) ^ quadratic(right, rank)


def chart(word):
    """Return normal-form parameters and the map from normal coordinates."""
    d = len(word).bit_length() - 1
    coordinate_bits = [1 << i for i in range(d)]

    def bilinear(x, y):
        return word[x ^ y] ^ word[x] ^ word[y] ^ word[0]

    basis = []
    remaining = coordinate_bits.copy()
    while True:
        pair = next(((u, v) for u, v in product(remaining, repeat=2) if bilinear(u, v)), None)
        if pair is None:
            break
        u, v = pair
        basis.extend(pair)
        remaining = [w ^ (u * bilinear(w, v)) ^ (v * bilinear(w, u))
                     for w in remaining if w not in pair]
    rank = len(basis)
    leader = next((w for w in remaining if word[w] != word[0]), None)
    if leader is not None:
        basis.append(leader)
        remaining = [w ^ (leader * (word[w] ^ word[0])) for w in remaining if w != leader]
    basis.extend(remaining)
    origin = 0
    for i in range(rank):
        if word[basis[i]] != word[0]:
            origin ^= basis[i ^ 1]
    if leader is not None and word[origin]:
        origin ^= leader
    linear = [0]
    for v in basis:
        linear.extend(x ^ v for x in linear[:])
    coordinates = affine(linear, origin)
    signature = rank, leader is not None, word[origin]
    assert len(set(coordinates)) == len(word)
    assert tuple(word[x] for x in coordinates) == normal_word(d, signature)
    return signature, coordinates


def normal_word(d, signature):
    rank, tail, constant = signature
    return tuple(quadratic(x, rank) ^ (tail * (x >> rank & 1)) ^ constant for x in range(1 << d))


def generators(d, signature):
    rank, tail, _ = signature
    degree = 1 << d
    low = (1 << rank) - 1
    distinguished = 1 << rank
    for v in range(1, 1 << rank):
        s = tuple(x ^ (v * polar(x, v, rank)) for x in range(degree))
        discrepancy = tuple(quadratic(s[x], rank) ^ quadratic(x, rank) for x in range(degree))
        if tail:
            yield tuple(s[x] ^ (distinguished * discrepancy[x]) for x in range(degree))
        else:
            a = next(a for a in range(1 << rank)
                     if all(polar(s[1 << i], a, rank) == discrepancy[1 << i] for i in range(rank)))
            yield affine(s, a)
    if tail:
        for i in range(rank):
            a = 1 << i
            yield tuple(((x & low) ^ a) | ((x & ~low) ^ (distinguished * polar(x, a, rank)))
                        for x in range(degree))
    for j in range(rank + tail, d):
        yield tuple(x ^ (1 << j) for x in range(degree))
        for i in range(d):
            if i != j:
                yield tuple(x ^ ((x >> i & 1) << j) for x in range(degree))


def closure(gens, degree):
    queue = [tuple(range(degree))]
    reached = set(queue)
    for x in queue:
        for g in gens:
            y = tuple(g[i] for i in x)
            if y not in reached:
                reached.add(y)
                queue.append(y)
    return reached


def all_quadratics(d):
    degree = 1 << d
    masks = tuple(i for i in range(degree) if i.bit_count() <= 2)
    for monomials in product((0, 1), repeat=len(masks)):
        yield tuple(sum(bit for mask, bit in zip(masks, monomials, strict=True) if x & mask == mask) % 2
                    for x in range(degree))


def main():
    forms = comparisons = 0
    for d in range(4):
        maps = tuple(affine(m, a) for m in binary_linear_maps(d) for a in range(1 << d))
        remaining = set(all_quadratics(d))
        forms += len(remaining)
        seen_signatures = set()
        while remaining:
            source = min(remaining)
            signature, coordinates = chart(source)
            assert signature not in seen_signatures
            seen_signatures.add(signature)
            assert move(normal_word(d, signature), coordinates) == source
            orbit = {move(source, action) for action in maps}
            for target in orbit:
                target_signature, target_chart = chart(target)
                assert target_signature == signature
                assert move(normal_word(d, signature), target_chart) == target
            remaining.difference_update(orbit)
            normal = normal_word(d, signature)
            found = closure(tuple(generators(d, signature)), 1 << d)
            expected = {p for p in maps if move(normal, p) == normal}
            assert found == expected
            comparisons += 1
    bent = normal_word(4, (4, False, 0))
    found = closure(tuple(generators(4, (4, False, 0))), 16)
    expected = {p for m in binary_linear_maps(4) for a in range(16)
                if move(bent, p := affine(m, a)) == bent}
    assert len(found) == 720 and found == expected
    print(f'{forms} truth tables, {comparisons} full affine stabilizer classes, '
          f'{len(found)} verified maps for the 16-point flat-spectrum example')


if __name__ == '__main__':
    main()
