"""Encode finite witness ranks as ordinary CNF or binary-ILP words."""

from dataclasses import dataclass, replace
from math import prod

from np.classic import BinaryILP, _ilp
from np.model import CNF


def _width(radix):
    return (radix - 1).bit_length()


def _odd_part(count):
    free = (count & -count).bit_length() - 1
    return free, count >> free


@dataclass(frozen=True)
class RankEncoding:
    source_count: int
    divisor: int
    target: CNF | BinaryILP
    radices: tuple[int, ...]
    complement: int = 0
    words: tuple[int, ...] | None = None

    def encode(self, index, tag=0):
        if type(index) is not int or not 0 <= index < self.source_count:
            raise ValueError('witness rank outside source range')
        if type(tag) is not int or not 0 <= tag < self.divisor:
            raise ValueError('tag outside fiber range')
        ordinal = index * self.divisor + tag
        if self.words is not None:
            word = self.words[ordinal]
        else:
            word = offset = 0
            for radix in self.radices:
                ordinal, digit = divmod(ordinal, radix)
                word |= digit << offset
                offset += _width(radix)
            word ^= self.complement
        return tuple(bool(word & (1 << bit)) for bit in range(self.target.nvars))

    def decode(self, word):
        if not self.target.accepts(word):
            raise ValueError('invalid target witness')
        bits = sum(1 << bit for bit, value in enumerate(word) if value)
        if self.words is not None:
            return divmod(self.words.index(bits), self.divisor)
        bits ^= self.complement
        ordinal, place = 0, 1
        for radix in self.radices:
            width = _width(radix)
            ordinal += place * (bits & ((1 << width) - 1))
            place *= radix
            bits >>= width
        return divmod(ordinal, self.divisor)


def _radices(count, radices):
    if type(count) is not int or count < 0:
        raise ValueError('nonnegative witness count required')
    if count == 0:
        return ()
    parts = (count,) if radices is None else tuple(radices)
    if any(type(part) is not int or part < 1 for part in parts) or prod(parts) != count:
        raise ValueError('radices must have the source witness count as product')
    return parts


def ranked_cnf(count, *, radices=None):
    parts = _radices(count, radices)
    if count == 0:
        return RankEncoding(0, 1, CNF(0, ((),)), ())
    clauses = []
    offset = 0
    for radix in parts:
        width = _width(radix)
        cap = radix - 1
        required = []
        for bit in reversed(range(width)):
            lit = -(offset + bit + 1)
            if cap & (1 << bit):
                required.append(lit)
            else:
                clauses.append((*required, lit))
        offset += width
    return RankEncoding(count, 1, CNF(offset, tuple(clauses)), parts)


def ranked_ilp(count, *, radices=None):
    parts = _radices(count, radices)
    if count == 0:
        return RankEncoding(0, 1, BinaryILP(0, ((),), (-1,), 1, 1), ())
    n = sum(map(_width, parts))
    rows, rhs = [], []
    complement = offset = 0
    for radix in parts:
        width = _width(radix)
        free, odd = _odd_part(radix)
        if odd > 1:
            active = width - free
            if odd == (1 << active) - 1:
                # Complement the forbidden all-one active word.
                coefficients = (-1,) * active
                complement |= odd << (offset + free)
                bound = -1
            else:
                # Complement exactly the one-bits of the cutoff to make rhs zero.
                cap = odd - 1
                coefficients = tuple(-(1 << i) if cap & (1 << i) else 1 << i for i in range(active))
                complement |= cap << (offset + free)
                bound = 0
            rows.append((0,) * (offset + free) + coefficients + (0,) * (n - offset - width))
            rhs.append(bound)
        offset += width
    return RankEncoding(count, 1, _ilp(n, rows, rhs), parts, complement)


def one_constraint_multiple(count, max_active_width, *, ilp=False):
    """Find the smallest one-constraint Mersenne multiple within the width budget."""
    if type(count) is not int or count < 0 or type(max_active_width) is not int or max_active_width < 0:
        raise ValueError('nonnegative witness count and width budget required')
    if count <= 1:
        return None
    free, odd = _odd_part(count)
    if (odd & (odd + 1)) == 0:
        # The exact rank representation already uses at most one constraint.
        return None
    residue = 1
    for width in range(1, max_active_width + 1):
        residue = (2 * residue) % odd
        if residue == 1:
            mersenne = (1 << width) - 1
            build = ranked_ilp if ilp else ranked_cnf
            encoding = build(mersenne << free)
            return replace(encoding, source_count=count, divisor=mersenne // odd)
    return None
