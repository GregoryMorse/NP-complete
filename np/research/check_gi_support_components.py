"""Exhaustive small-field replay for the GI support-component lemmas."""

from collections import Counter
from itertools import product
from random import Random


def image(columns, vector, prime):
    return tuple(sum(a * b for a, b in zip(row, vector, strict=True)) % prime
                 for row in zip(*columns))


def coordinates(vectors, dimension, prime):
    """Make a small exhaustive coordinate table in a support basis."""
    basis = []
    table = {(0,) * dimension: ()}
    for vector in vectors:
        if vector in table:
            continue
        table = {
            tuple((a + coefficient * b) % prime for a, b in zip(u, vector, strict=True)):
            (*word, coefficient)
            for u, word in table.items() for coefficient in range(prime)
        }
        basis.append(vector)
    return basis, table


def components(support, dimension, prime):
    basis, table = coordinates(sorted(support), dimension, prime)
    blocks = [{i} for i in range(len(basis))]
    for vector in support:
        used = {i for i, coefficient in enumerate(table[vector]) if coefficient}
        touching = [block for block in blocks if block & used]
        if touching:
            blocks = [block for block in blocks if not block & used]
            blocks.append(set.union(*touching))
    return [
        (tuple(basis[i] for i in sorted(block)),
         frozenset(vector for vector in support
                   if all(not coefficient or i in block
                          for i, coefficient in enumerate(table[vector]))))
        for block in blocks
    ]


def scalar_multiple(source, target, prime):
    return any(tuple(a * scalar % prime for a in source) == target
               for scalar in range(prime))


def check_algebra(points, matrices, dimension, prime):
    checked = 0
    for mask in range(1 << len(points)):
        support = {x for i, x in enumerate(points) if mask & (1 << i)}
        blocks = components(support, dimension, prime)
        for matrix in matrices:
            actual = all(scalar_multiple(x, image(matrix, x, prime), prime) for x in support)
            expected = all(
                any(all(image(matrix, v, prime) == tuple(a * scalar % prime for a in v)
                        for v in basis) for scalar in range(prime))
                for basis, _ in blocks
            )
            assert actual == expected, (prime, support, matrix)
            checked += 1
    return checked


def transformed(multiset, matrix, prime):
    return Counter({(image(matrix, x, prime), color): k for (x, color), k in multiset.items()})


def span_partition(multiset, dimension, prime):
    support = {x for x, _ in multiset if any(x)}
    return {
        frozenset(coordinates(basis, dimension, prime)[1]): basis
        for basis, _ in components(support, dimension, prime)
    }


def component_match(source, target, group, dimension, prime):
    zero = (0,) * dimension
    if Counter({c: k for (x, c), k in source.items() if x == zero}) != Counter(
            {c: k for (x, c), k in target.items() if x == zero}):
        return []
    left = span_partition(source, dimension, prime)
    right = span_partition(target, dimension, prime)
    left_rows = {span: Counter({(x, c): k for (x, c), k in source.items() if x in span and x != zero})
                 for span in left}
    right_rows = {span: Counter({(x, c): k for (x, c), k in target.items() if x in span and x != zero})
                  for span in right}
    successful = []
    for matrix in group:
        if len(left) != len(right):
            continue
        for span in left:
            destination = frozenset(image(matrix, x, prime) for x in span)
            if destination not in right or transformed(left_rows[span], matrix, prime) != right_rows[destination]:
                break
        else:
            successful.append(matrix)
    return successful


def check_transports(vectors, matrices, dimension, prime):
    group = [matrix for matrix in matrices if len(coordinates(matrix, dimension, prime)[0]) == dimension]
    triangular = [matrix for matrix in group
                  if all(not column[row] for j, column in enumerate(matrix) for row in range(j+1, dimension))]
    rng = Random(31 + prime)
    count = 0
    for allowed in (group, triangular):
        for i in range(80):
            source = Counter((rng.choice(vectors), rng.randrange(3)) for _ in range(i % 11))
            target = transformed(source, rng.choice(group), prime)
            if i % 3 == 2:
                target[rng.choice(vectors), 2] += 1
            actual = [matrix for matrix in allowed if transformed(source, matrix, prime) == target]
            assert component_match(source, target, allowed, dimension, prime) == actual
            identity = tuple(tuple(int(i == j) for i in range(dimension)) for j in range(dimension))
            empty = Counter()
            assert identity in component_match(empty, empty, allowed, dimension, prime)
            count += 1
    return count


def main():
    algebra = transports = 0
    for prime, dimension in ((2, 3), (3, 2)):
        vectors = tuple(product(range(prime), repeat=dimension))
        matrices = tuple(product(vectors, repeat=dimension))
        algebra += check_algebra(vectors[1:], matrices, dimension, prime)
        transports += check_transports(vectors, matrices, dimension, prime)
    print(f'{algebra} endomorphism checks and {transports} full transporter comparisons passed.')


if __name__ == '__main__':
    main()
