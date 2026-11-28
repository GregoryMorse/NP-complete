"""Indexed set packing, distinct-row X3C, and distinct-triple 3DM relations."""

from collections import Counter
from dataclasses import dataclass
from itertools import combinations, permutations
from math import comb, perm
from np.classic import ExactCover, _bits, signed_bits
from .common import Profile
from . import independent_sets, exact_cover


def set_parameters(universe, rows):
    u, t = universe, len(rows)
    frequencies = Counter(i for row in rows for i in row)
    return dict(
        u=u,
        t=t,
        I=sum(map(len, rows)),
        s_max=max(map(len, rows), default=0),
        n_empty=rows.count(()),
        f_max=max(frequencies.values(), default=0),
        element_id_bits=max(1, (u - 1).bit_length()),
        set_id_bits=max(1, (t - 1).bit_length()),
        indexed_sets=True,
        witness_bits=t,
    )


@dataclass(frozen=True)
class SetPacking(Profile):
    universe: int
    sets: tuple
    threshold: int

    def __post_init__(self):
        normalized = ExactCover(self.universe, self.sets)
        if type(self.threshold) is not int:
            raise ValueError("integer cardinality threshold required")
        object.__setattr__(self, "sets", normalized.sets)

    kind = "set-packing"

    @property
    def parameters(self):
        return dict(
            **set_parameters(self.universe, self.sets),
            k=self.threshold,
            b_k=signed_bits((self.threshold,)),
            threshold_semantics="at_least",
            kind=self.kind,
        )

    def accepts(self, w):
        if not _bits(w, len(self.sets)) or sum(w) < self.threshold:
            return False
        used = set()
        for yes, row in zip(w, self.sets):
            if yes:
                if used.intersection(row):
                    return False
                used.update(row)
        return True


@dataclass(frozen=True)
class ExactThreeCover(Profile):
    universe: int
    sets: tuple

    def __post_init__(self):
        normalized = ExactCover(self.universe, self.sets)
        if self.universe % 3 or any(len(row) != 3 for row in normalized.sets):
            raise ValueError(
                "X3C needs a multiple-of-three universe and three-element rows"
            )
        if len(set(normalized.sets)) != len(normalized.sets):
            raise ValueError(
                "X3C has distinct rows; use indexed exact cover for duplicates"
            )
        object.__setattr__(self, "sets", normalized.sets)

    kind = "x3c"

    @property
    def parameters(self):
        return dict(
            **set_parameters(self.universe, self.sets),
            q=self.universe // 3,
            uniformity=3,
            distinct_rows=True,
            kind=self.kind,
        )

    def accepts(self, w):
        if not _bits(w, len(self.sets)) or sum(w) * 3 != self.universe:
            return False
        chosen = [i for yes, row in zip(w, self.sets) if yes for i in row]
        return len(set(chosen)) == self.universe


def triples(part_sizes, rows):
    sizes = tuple(part_sizes)
    values = tuple(tuple(row) for row in rows)
    if len(sizes) != 3 or any(type(n) is not int or n < 0 for n in sizes):
        raise ValueError("three nonnegative part sizes required")
    if any(
        len(row) != 3
        or any(type(v) is not int or not 0 <= v < n for v, n in zip(row, sizes))
        for row in values
    ):
        raise ValueError("triple coordinates outside declared parts")
    if len(set(values)) != len(values):
        raise ValueError("3DM triples are distinct")
    return sizes, values


class MatchingRelation(Profile):
    @property
    def universe(self):
        return sum(self.part_sizes)

    @property
    def sets(self):
        x, y, _ = self.part_sizes
        return tuple((a, x + b, x + y + c) for a, b, c in self.triples)

    @property
    def parameters(self):
        x, y, z = self.part_sizes
        widths = tuple(max(1, (n - 1).bit_length()) for n in self.part_sizes)
        t = len(self.triples)
        return dict(
            n_X=x,
            n_Y=y,
            n_Z=z,
            t=t,
            I=3 * t,
            k=self.threshold,
            b_k=signed_bits((self.threshold,)),
            part_id_bits=widths,
            coordinate_payload_bits=t * sum(widths),
            witness_bits=t,
            distinct_triples=True,
            perfect=self.perfect,
            threshold_semantics="equal_part_size" if self.perfect else "at_least",
            kind=self.kind,
        )

    def accepts(self, w):
        if not _bits(w, len(self.triples)) or sum(w) < self.threshold:
            return False
        selected = [row for row, yes in zip(self.triples, w) if yes]
        return all(
            len({row[axis] for row in selected}) == len(selected) for axis in range(3)
        )


@dataclass(frozen=True)
class ThreeMatching(MatchingRelation):
    part_sizes: tuple
    triples: tuple
    threshold: int

    def __post_init__(self):
        sizes, rows = triples(self.part_sizes, self.triples)
        if type(self.threshold) is not int:
            raise ValueError("integer cardinality threshold required")
        object.__setattr__(self, "part_sizes", sizes)
        object.__setattr__(self, "triples", rows)

    perfect = False
    kind = "3-dimensional-matching"


@dataclass(frozen=True)
class PerfectThreeMatching(MatchingRelation):
    part_size: int
    triples: tuple

    def __post_init__(self):
        _, rows = triples((self.part_size,) * 3, self.triples)
        object.__setattr__(self, "triples", rows)

    @property
    def part_sizes(self):
        return (self.part_size,) * 3

    @property
    def threshold(self):
        return self.part_size

    perfect = True
    kind = "perfect-3-dimensional-matching"


def conflict_masks(rows):
    columns = {}
    for j, row in enumerate(rows):
        for element in row:
            columns[element] = columns.get(element, 0) | (1 << j)
    result = []
    for j, row in enumerate(rows):
        neighbors = 0
        for element in row:
            neighbors |= columns[element]
        result.append(neighbors & ~(1 << j))
    return tuple(result)


def exact_cover_if_tight(p):
    """A capacity-tight matching/packing covers its entire universe."""
    if isinstance(p, (ExactThreeCover, PerfectThreeMatching)):
        return True
    if isinstance(p, ThreeMatching):
        return len(set(p.part_sizes)) == 1 and p.threshold == p.part_sizes[0]
    if p.sets:
        width = len(p.sets[0])
        return (
            width > 0
            and all(len(row) == width for row in p.sets)
            and p.universe % width == 0
            and p.threshold == p.universe // width
        )
    return False


def impossible_capacity(p):
    if isinstance(p, ThreeMatching):
        return p.threshold > min(p.part_sizes)
    if isinstance(p, SetPacking) and p.sets:
        width = len(p.sets[0])
        if width and all(len(row) == width for row in p.sets):
            return p.threshold > p.universe // width
    return False


def models(p):
    if impossible_capacity(p):
        return iter(())
    if exact_cover_if_tight(p):
        return exact_cover.models(p)
    return independent_sets.models(conflict_masks(p.sets), p.threshold)


def count(p):
    if impossible_capacity(p):
        return 0
    if exact_cover_if_tight(p):
        return exact_cover.count(p)
    return independent_sets.count(conflict_masks(p.sets), p.threshold)


def oracle_work(p, limit):
    """Independent matching enumeration bound, stopped once it exceeds limit."""
    x, y, z = p.part_sizes
    low = p.threshold if p.perfect else max(0, p.threshold)
    high = min(len(p.triples), x, y, z)
    if p.perfect:
        high = min(high, p.part_size)
    total = 0
    for j in range(low, high + 1):
        total += comb(x, j) * perm(y, j) * perm(z, j)
        if total > limit:
            return limit + 1
    return total


def matching_oracle(p):
    """Choose ordered coordinate injections; unrelated to the native engines."""
    x, y, z = p.part_sizes
    lookup = {row: i for i, row in enumerate(p.triples)}
    low = p.threshold if p.perfect else max(0, p.threshold)
    high = min(len(p.triples), x, y, z)
    if p.perfect:
        high = min(high, p.part_size)
    for j in range(low, high + 1):
        for first in combinations(range(x), j):
            for second in permutations(range(y), j):
                for third in permutations(range(z), j):
                    selected = tuple(zip(first, second, third))
                    if all(row in lookup for row in selected):
                        chosen = {lookup[row] for row in selected}
                        yield tuple(i in chosen for i in range(len(p.triples)))


def exact_three_oracle(p):
    """Independent fixed-cardinality row subsets; other weights violate X3C."""
    required = p.universe // 3
    if required > len(p.sets):
        return
    for chosen in combinations(range(len(p.sets)), required):
        covered = {element for j in chosen for element in p.sets[j]}
        if len(covered) == p.universe:
            selected = set(chosen)
            yield tuple(j in selected for j in range(len(p.sets)))
