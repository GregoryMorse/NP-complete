"""Polynomial witness ranks for complete graphs at the spanning threshold."""

from math import factorial

from np.encodings.binary_domains import upper_bound_clauses
from np.families.walks import LongestWalk
from np.model import CNF
from np.reductions import Reduction, cnf_to_3cnf


def applies(source):
    """The graph must be complete and every valid witness must span it."""
    if not isinstance(source, LongestWalk):
        return False
    n = source.graph.nvertices
    return (n >= (3 if source.cyclic else 2) and source.minimum == n and
            2 * len(source.graph.edges) == n * (n - 1))


def count(source):
    if not applies(source):
        raise ValueError('requires a complete graph at its spanning threshold')
    return factorial(source.graph.nvertices - int(source.cyclic)) // 2


def _exchange_endpoints(word):
    word[0], word[-2] = word[-2], word[0]


def _rank(source, witness):
    """Leave the final two unused labels in ascending order."""
    root = int(source.cyclic)
    reordered = list(witness[root:])
    _exchange_endpoints(reordered)
    remaining = list(range(root, source.graph.nvertices))
    result = 0
    for label in reordered[:-2]:
        digit = remaining.index(label)
        result = len(remaining) * result + digit
        remaining.pop(digit)
    return result


def _unrank(source, value):
    root = int(source.cyclic)
    remaining = list(range(root, source.graph.nvertices))
    digits = []
    for radix in range(3, len(remaining) + 1):
        value, digit = divmod(value, radix)
        digits.append(digit)
    if value:
        raise ValueError('rank is out of range')
    reordered = [remaining.pop(i) for i in reversed(digits)]
    reordered.extend(remaining)
    _exchange_endpoints(reordered)
    return (0, *reordered) if source.cyclic else tuple(reordered)


def interval(capacity):
    """Emit the bound in the audited high-bit-first clause and literal order."""
    if capacity <= 0:
        raise ValueError('the witness interval must be nonempty')
    width = (capacity - 1).bit_length()
    rows = tuple(upper_bound_clauses(range(1, width + 1), capacity - 1))
    return CNF(width, tuple(tuple(reversed(row)) for row in reversed(rows)))


def cnf_vector(capacity, *, width_three=False):
    """Exact variables, clauses, literal occurrences and width from the rank count."""
    cap = capacity - 1
    width = cap.bit_length()
    lengths = [1 + (cap >> (i + 1)).bit_count() for i in range(width) if not (cap >> i) & 1]
    extra = sum(max(0, length - 3) for length in lengths) if width_three else 0
    return (width + extra, len(lengths) + 3 * extra, sum(lengths) + 6 * extra,
            min(3, max(lengths, default=0)) if width_three else max(lengths, default=0))


def build(source, *, width_three=False, contract='exact'):
    """Rank the source directly into SAT or into the audited width-three layout."""
    capacity = count(source)
    counts = {'decision': 'decision_only', 'exact': 'bijective', 'strict_division': 'constant_factor'}
    if contract not in counts:
        raise ValueError('unknown counting contract')
    divisor = 2 if contract == 'strict_division' else 1
    base = interval(1 if contract == 'decision' else capacity * divisor)
    split = cnf_to_3cnf(base) if width_three else None
    target = split.target if split else base
    destination = '3sat' if width_three else 'sat'

    def encode_tagged(witness, tag):
        if not source.accepts(witness):
            raise ValueError('invalid complete-graph walk witness')
        value = 0 if contract == 'decision' else _rank(source, witness) * divisor + tag
        bits = tuple(bool((value >> i) & 1) for i in range(base.nvars))
        return split.encode(bits) if split else bits

    def decode_tagged(witness):
        if not target.accepts(witness):
            raise ValueError('invalid target witness')
        bits = split.decode(witness) if split else witness
        value, tag = divmod(sum(1 << i for i, bit in enumerate(bits) if bit), divisor)
        return _unrank(source, value), tag

    return Reduction(f'complete-spanning:{source.kind}:{destination}:{contract}',
                     source.kind, destination, source, target, counts[contract], target.size,
                     lambda w: decode_tagged(w)[0], lambda w: encode_tagged(w, 0),
                     {'count_factor': 2} if divisor == 2 else None,
                     encode_tagged if divisor == 2 else None, decode_tagged if divisor == 2 else None)
