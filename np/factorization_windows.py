"""Deductions from exact shared operand bits inside bounded carry windows."""

from collections import defaultdict
from dataclasses import dataclass
from itertools import combinations

from .factorization_carries import _column_bounds, _masks, _validate, carry_possible, factor_bits
from .model import Clause


@dataclass(frozen=True)
class WindowDeductions:
    clauses: tuple[Clause, ...]
    examined_windows: int
    checked_assignments: int


@dataclass(frozen=True)
class ColumnPairScan:
    feasible: bool
    examined: int
    tightened: int
    excluded_totals: int


def _carry_envelopes(number, bounds):
    """Forward reachability and conservative reverse ranges at column boundaries."""
    forward = [(0, 0)]
    for j, (lower, upper) in enumerate(bounds):
        lo, hi = forward[-1]
        digit = number >> j & 1
        forward.append(((lo + lower - digit + 1) // 2, (hi + upper - digit) // 2))
        if forward[-1][0] > forward[-1][1]:
            return None
    final = number >> len(bounds)
    if not forward[-1][0] <= final <= forward[-1][1]:
        return None
    suffix = [(final, final)]
    for j in reversed(range(len(bounds))):
        lower, upper = bounds[j]
        lo, hi = suffix[-1]
        digit = number >> j & 1
        suffix.append((max(forward[j][0], 2 * lo + digit - upper),
                       min(forward[j][1], 2 * hi + digit - lower)))
    return forward, tuple(reversed(suffix))


def _unknown_support(start, stop, left, right, unknown, max_unknowns):
    support = []
    for index, (word, other) in enumerate(((left, right), (right, left))):
        first = max(0, start - len(other) + 1)
        end = min(len(word), stop)
        mask = unknown[index] & (((1 << end) - 1) ^ ((1 << first) - 1))
        if len(support) + mask.bit_count() > max_unknowns:
            return ()
        offset = len(left) if index else 0
        while mask:
            bit = mask & -mask
            support.append(offset + bit.bit_length())
            mask ^= bit
    return tuple(support)


def _weighted_terms(start, stop, left, right, support):
    local = {wire: 1 << index for index, wire in enumerate(support)}
    terms = defaultdict(int)
    for j in range(start, stop):
        for i in range(max(0, j - len(right) + 1), min(j + 1, len(left))):
            a, b = left[i], right[j - i]
            if a is False or b is False:
                continue
            required = 0
            if a is None:
                required |= local[i + 1]
            if b is None:
                required |= local[len(left) + j - i + 1]
            terms[required] += 1 << (j - start)
    return tuple(terms.items())


def _projections(support, worlds, count):
    polarities = []
    for i, wire in enumerate(support):
        stride = 1 << i
        lower = (1 << stride) - 1
        zeros = worlds & sum(lower << start for start in range(0, count, 2 * stride))
        ones = worlds ^ zeros
        if not zeros:
            yield (wire,)
        elif not ones:
            yield (-wire,)
        else:
            polarities.append(((wire, zeros), (-wire, ones)))
    for x, y in combinations(polarities, 2):
        for p, values_x in x:
            for q, values_y in y:
                if not values_x & values_y:
                    yield (p, q)


def window_deductions(number, left, right, *, columns=4, max_unknowns=10, max_assignments=65_536):
    """Learn units and binary clauses over concatenated little-endian operand wires."""
    left, right = tuple(left), tuple(right)
    _validate(number, left, right)
    if columns < 2 or min(max_unknowns, max_assignments) < 0:
        raise ValueError("window width must be at least two and budgets must be nonnegative")
    if not left or not right:
        return WindowDeductions(((),) if number else (), 0, 0)
    bounds = tuple(_column_bounds(left, right))
    envelopes = _carry_envelopes(number, bounds)
    if envelopes is None:
        return WindowDeductions(((),), 0, 0)
    forward, suffix = envelopes
    columns = min(columns, len(bounds))
    radix = 1 << columns
    unknown = tuple(ones ^ possible for ones, possible in map(_masks, (left, right)))
    deductions = {}
    windows = trials = 0
    for start in range(len(bounds) - columns + 1):
        stop = start + columns
        support = _unknown_support(start, stop, left, right, unknown, max_unknowns)
        if not support or len(support) >= max(0, max_assignments - trials).bit_length():
            continue
        count = 1 << len(support)
        terms = _weighted_terms(start, stop, left, right, support)
        digit = (number >> start) % radix
        lo, hi = forward[start]
        end_lo, end_hi = suffix[stop]
        worlds = 0
        windows += 1
        trials += count
        for assignment in range(count):
            weighted = sum(value for required, value in terms if assignment & required == required)
            minimum = (lo + weighted - digit + radix - 1) // radix
            maximum = (hi + weighted - digit) // radix
            if max(end_lo, minimum) <= min(end_hi, maximum):
                worlds |= 1 << assignment
        if not worlds:
            return WindowDeductions(((),), windows, trials)
        deductions.update((clause, None) for clause in _projections(support, worlds, count))
    return WindowDeductions(tuple(deductions), windows, trials)


def factor_window_deductions(number, left_width, right_width, *, columns):
    """Derive portable clauses under the exact-width and oddness constraints."""
    return window_deductions(number, factor_bits(number, left_width), factor_bits(number, right_width),
                             columns=columns)


def additional_window_clauses(number, widths, clauses):
    """Keep clauses whose negations survive the independent-column check."""
    domains = tuple(factor_bits(number, width) for width in widths)
    extra = []
    for clause in clauses:
        left, right = map(list, domains)
        for literal in clause:
            index = abs(literal) - 1
            if index < widths[0]:
                left[index] = literal < 0
            else:
                right[index - widths[0]] = literal < 0
        if carry_possible(number, left, right):
            extra.append(clause)
    return tuple(extra)


def _add_vertex(zero, one, bit, weight):
    return (0 if bit is True else zero | one,
            0 if bit is False else zero | (one << weight))


def _chain_totals(left, right, j):
    """Bitset for d[j] + 2*d[j+1] along the alternating operand path."""
    zero, one = 1, 0
    last = min(j + 1, len(left) - 1)
    for i in range(max(0, j - len(right) + 1), last + 1):
        other = j + 1 - i
        if other < len(right):
            zero, one = _add_vertex(zero, one, right[other], 1)
        zero, one = _add_vertex(zero, one, left[i], 2)
    if j >= last:
        zero, one = _add_vertex(zero, one, right[j - last], 1)
    return zero | one


MAX_WINDOW_COLUMNS = 8


def _window_totals(left, right, start, columns):
    """Exact bitset of weighted totals using the last columns-1 reversed bits."""
    keep = (1 << (columns - 1)) - 1
    first = max(0, start - len(right) + 1)
    stop = min(start + columns, len(left))
    table = {0: 1}
    for i in range(first - columns + 1, stop):
        j = start - i
        a = left[i] if i >= first else False
        b = right[j] if 0 <= j < len(right) else False
        choices = (0, 1) if b is None else (int(b),)
        following = {}
        for history, totals in table.items():
            for bit in choices:
                weights = (history << 1) | bit
                active = weights & keep
                reachable = totals if a is not True else 0
                if a is not False:
                    reachable |= totals << weights
                following[active] = following.get(active, 0) | reachable
        table = following
    support = 0
    for totals in table.values():
        support |= totals
    return support


def window_totals(left, right, start, columns):
    """Return exact attainable totals for one raw convolution window as an integer bitset."""
    left, right = tuple(left), tuple(right)
    _validate(0, left, right)
    if not left or not right or not 1 <= columns <= MAX_WINDOW_COLUMNS:
        raise ValueError("window requires nonempty operands and one to eight columns")
    if not 0 <= start <= len(left) + len(right) - 1 - columns:
        raise ValueError("window must fit the raw convolution")
    return _window_totals(left, right, start, columns)


def _range_mask(lower, upper):
    return ((1 << (upper - lower + 1)) - 1) << lower if lower <= upper else 0


def _supported_totals(totals, incoming, outgoing, digit):
    lo, hi = incoming
    end_lo, end_hi = outgoing
    lower = max(0, 4 * end_lo + digit - hi)
    upper = min(totals.bit_length() - 1, 4 * end_hi + digit - lo)
    selected = totals & _range_mask(lower, upper)
    # The allowed intervals overlap when incoming carries span four consecutive values.
    if hi - lo >= 3:
        return selected
    compatible = 0
    while selected:
        bit = selected & -selected
        value = bit.bit_length() - 1
        minimum = (lo + value - digit + 3) // 4
        maximum = (hi + value - digit) // 4
        if max(end_lo, minimum) <= min(end_hi, maximum):
            compatible |= bit
        selected ^= bit
    return compatible


def scan_column_pairs(number, left, right):
    """Check every adjacent pair without enumerating assignments to its operand bits."""
    left, right = tuple(left), tuple(right)
    _validate(number, left, right)
    if not left or not right:
        return ColumnPairScan(number == 0, 0, 0, 0)
    bounds = tuple(_column_bounds(left, right))
    envelopes = _carry_envelopes(number, bounds)
    if envelopes is None:
        return ColumnPairScan(False, 0, 0, 0)
    forward, suffix = envelopes
    tightened = excluded = 0
    for j, ((lo, hi), (other_lo, other_hi)) in enumerate(zip(bounds, bounds[1:])):
        if hi == lo:
            relaxed = sum(1 << (lo + 2 * term) for term in range(other_lo, other_hi + 1))
        else:
            relaxed = _range_mask(lo + 2 * other_lo, hi + 2 * other_hi)
        boundaries = forward[j], suffix[j + 2], number >> j & 3
        independent = _supported_totals(relaxed, *boundaries)
        exact = _supported_totals(_chain_totals(left, right, j), *boundaries)
        removed = (independent & ~exact).bit_count()
        tightened += bool(removed)
        excluded += removed
        if not exact:
            return ColumnPairScan(False, j + 1, tightened, excluded)
    return ColumnPairScan(True, len(bounds) - 1, tightened, excluded)
