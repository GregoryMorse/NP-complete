"""Replay the correlation and lifting steps with explicit small groups."""

from collections import Counter
from itertools import permutations, product
from random import Random


def action_table(maps, values, function):
    return [{x: function(mapping, x) for x in values} for mapping in maps]


def move(rows, mapping):
    return Counter({(mapping[value], color): count for (value, color), count in rows.items()})


def project(rows, projection):
    result = Counter()
    for (value, _), count in rows.items():
        result[projection(value), 0] += count
    return result


def partition(rows, projection):
    out = {}
    for (value, color), count in rows.items():
        out.setdefault(projection(value), Counter())[value, color] = count
    return out


def tuple_transport(source, target, candidates, parts):
    """Finite version of the ordered-block prefix query."""
    if not parts:
        return candidates if sum_colors(source) == sum_colors(target) else []
    split = parts[0]
    left = partition(source, split)
    right = partition(target, split)
    if len(left) != len(right):
        return []
    options = [
        (mapping, {value: split(mapping[next(iter(rows))[0]]) for value, rows in left.items()})
        for mapping in candidates
    ]
    options = [(mapping, images) for mapping, images in options if all(
        image in right and sum(left[value].values()) == sum(right[image].values())
        for value, image in images.items()
    )]
    for value, rows in left.items():
        by_image = {}
        for mapping, images in options:
            by_image.setdefault(images[value], []).append(mapping)
        accepted = {id(mapping) for image, maps in by_image.items()
                    for mapping in tuple_transport(rows, right[image], maps, parts[1:])}
        options = [(mapping, images) for mapping, images in options if id(mapping) in accepted]
    return [mapping for mapping, _ in options]


def sum_colors(rows):
    result = Counter()
    for (_, color), count in rows.items():
        result[color] += count
    return result


def join_transport(source, target, candidates, parts):
    projected_source = [project(source, split) for split in parts]
    projected_target = [project(target, split) for split in parts]
    target_join = Counter({(tuple(split(value) for split in parts), color): count
                           for (value, color), count in target.items()})
    result = []
    for mapping in candidates:
        for split, left, right in zip(parts, projected_source, projected_target, strict=True):
            image = {split(value): split(mapping[value]) for value, _ in source}
            moved = Counter({(image[value], color): count for (value, color), count in left.items()})
            if moved != right:
                break
        else:
            mapped_join = Counter({(tuple(split(mapping[value]) for split in parts), color): count
                                   for (value, color), count in source.items()})
            if mapped_join == target_join:
                result.append(mapping)
    return result


def monomial_affine(parameters, vector):
    order, signs, shift = parameters
    return tuple((sign * vector[i] + offset) % 3
                 for i, sign, offset in zip(order, signs, shift, strict=True))


def projected_edges(source, target, parameters, maps):
    """Check all coordinates, then encode correlations as occupied-value edges."""
    left = [project(source, lambda x, i=i: x[i]) for i in range(2)]
    right = [project(target, lambda x, i=i: x[i]) for i in range(2)]

    def edges(rows):
        return {
            (frozenset(enumerate(point)), color, multiplicity)
            for (point, color), multiplicity in rows.items()
        }

    target_edges = edges(target)
    source_edges = edges(source)
    result = []
    for (order, signs, shift), mapping in zip(parameters, maps, strict=True):
        to_index = {i: j for j, i in enumerate(order)}

        def image(vertex):
            i, value = vertex
            j = to_index[i]
            return j, (signs[j] * value + shift[j]) % 3

        if any(Counter({(image((i, value))[1], 0): mass for (value, _), mass in left[i].items()})
               != right[to_index[i]] for i in range(2)):
            continue
        mapped = {(frozenset(map(image, edge)), color, mass) for edge, color, mass in source_edges}
        if mapped == target_edges:
            result.append(mapping)
    return result


def compare(values, maps, case_solver, seed, fixed=()):
    rng = Random(seed)
    cases = list(fixed)
    for i in range(96):
        source = Counter((rng.choice(values), rng.randrange(2)) for _ in range(i % 11))
        target = move(source, rng.choice(maps))
        if i % 4 == 2:
            target[rng.choice(values), 1] += 1
        cases.append((source, target))
    for source, target in cases:
        expected = [mapping for mapping in maps if move(source, mapping) == target]
        assert case_solver(source, target) == expected
    return len(cases)


def main():
    bits = tuple(range(16))
    permutations4 = tuple(permutations(range(4)))
    maps = action_table(permutations4, bits, lambda perm, bitset: sum(
        1 << perm[i] for i in range(4) if bitset & (1 << i)
    ))
    # Test the restriction of each coset by the first pair image.
    by_pair = {}
    for mapping in maps:
        by_pair.setdefault(mapping[3], []).append(mapping)

    def hyperedges(source, target):
        accepted = set()
        for branch in by_pair.values():
            # Pull back by one branch representative to align the two blocks.
            inverse = {y: x for x, y in branch[0].items()}
            aligned = move(target, inverse)
            aligned_maps = [{x: inverse[y] for x, y in m.items()} for m in branch]
            survivors = {id(m) for m in join_transport(
                source, aligned, aligned_maps, (lambda x: x & 3, lambda x: x & 12))}
            accepted.update(id(m) for m, aligned_map in zip(branch, aligned_maps, strict=True)
                            if id(aligned_map) in survivors)
        return [mapping for mapping in maps if id(mapping) in accepted]

    edges = compare(bits, maps, hyperedges, 19, fixed=(
        (Counter({(0, 0): 1, (15, 0): 1}), Counter({(3, 0): 1, (12, 0): 1})),
    ))
    vectors = tuple(product(range(3), repeat=2))
    parameters = tuple(product(permutations(range(2)), product((1, 2), repeat=2), vectors))
    maps = action_table(parameters, vectors, monomial_affine)
    summands = compare(vectors, maps, lambda a, b: projected_edges(a, b, parameters, maps), 73, fixed=(
        (Counter({((0, 0), 0): 1, ((1, 1), 0): 1}),
         Counter({((0, 0), 0): 1, ((0, 1), 0): 1, ((1, 0), 0): 1})),
        (Counter(((x, y), int(x == y)) for x, y in product(range(2), repeat=2)),
         Counter(((x, y), x) for x, y in product(range(2), repeat=2))),
    ))
    triangular = tuple(product(range(3), (1, 2), (1, 2), vectors))

    def triangular_affine(parameters, vector):
        shear, a, b, (u, v) = parameters
        x, y = vector
        return (a*x + shear*y + u) % 3, (b*y + v) % 3

    maps = action_table(triangular, vectors, triangular_affine)
    fibers = compare(vectors, maps, lambda a, b: tuple_transport(
        a, b, maps, (lambda x: x[1], lambda x: x)), 97)
    print(f'{edges} hyperedge, {summands} affine summand, and {fibers} affine fiber transporters passed.')


if __name__ == '__main__':
    main()
