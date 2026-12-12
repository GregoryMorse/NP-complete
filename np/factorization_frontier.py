"""Exact low-prefix boundaries for odd products with declared operand widths."""

from dataclasses import dataclass

from .factorization_carries import carry_possible, factor_bits


@dataclass(frozen=True)
class PrefixState:
    left_low: int
    right_low: int
    left_high: tuple[int, int]
    right_high: tuple[int, int]
    quotient: int


def _high_bounds(width, radix, low):
    return ((1 << (width - 1)) - low + radix - 1) // radix, ((1 << width) - 1 - low) // radix


def viable_prefixes(number, left_width, right_width, cut, *, max_prefixes=65_536, carry_filter=False):
    """Return the radix and states surviving the selected necessary checks."""
    if number <= 0 or not number & 1:
        raise ValueError("the frontier requires a positive odd product")
    if min(left_width, right_width) < 1 or not 0 <= cut <= min(left_width, right_width):
        raise ValueError("cut must fit both positive operand widths")
    # Check the budget before enumerating or constructing a radix too large for it.
    if max_prefixes < 1 or max(0, cut - 1) >= max_prefixes.bit_length():
        raise ValueError("prefix budget exceeded")
    radix = 1 << cut
    target_residue = number % radix
    states = []
    for a in range(1, radix, 2) if cut else (0,):
        b = target_residue * pow(a, -1, radix) % radix if cut else 0
        left_high = _high_bounds(left_width, radix, a)
        right_high = _high_bounds(right_width, radix, b)
        lo_a, hi_a = left_high
        lo_b, hi_b = right_high
        if lo_a > hi_a or lo_b > hi_b:
            continue
        minimum = (radix * lo_a + a) * (radix * lo_b + b)
        maximum = (radix * hi_a + a) * (radix * hi_b + b)
        if not minimum <= number <= maximum:
            continue
        if carry_filter:
            left = factor_bits(number, left_width, (bool(a >> i & 1) for i in range(cut)))
            right = factor_bits(number, right_width, (bool(b >> i & 1) for i in range(cut)))
            if not carry_possible(number, left, right):
                continue
        states.append(PrefixState(a, b, left_high, right_high, (number - a * b) // radix))
    return radix, tuple(states)


def prefix_units(radix, states, left, right):
    """Shared clauses for bits fixed across the surviving prefix states."""
    if len(left) != radix.bit_length() - 1 or len(left) != len(right):
        raise ValueError("unit projection needs both low words at the cut width")
    if not states:
        return ((),)
    units = []
    for wires, values in ((left, (s.left_low for s in states)), (right, (s.right_low for s in states))):
        all_ones, any_ones = radix - 1, 0
        for value in values:
            all_ones &= value
            any_ones |= value
        for bit, wire in enumerate(wires):
            if all_ones >> bit & 1:
                units.append((wire,))
            elif not any_ones >> bit & 1:
                units.append((-wire,))
    return tuple(units)


def _completions(state, radix):
    """Reference oracle for one state, scanning its smaller suffix interval."""
    a, b = state.left_low, state.right_low
    lo_a, hi_a = state.left_high
    lo_b, hi_b = state.right_high
    reverse = hi_a - lo_a > hi_b - lo_b
    if reverse:
        a, b = b, a
        lo_a, hi_a, lo_b, hi_b = lo_b, hi_b, lo_a, hi_a
    pairs = []
    for high in range(lo_a, hi_a + 1):
        other, remainder = divmod(state.quotient - b * high, radix * high + a)
        if not remainder and lo_b <= other <= hi_b:
            pairs.append((other, high) if reverse else (high, other))
    return tuple(sorted(pairs))


def measure_cut(number, left_width, right_width, cut, *, max_trials=65_536):
    """Measure coarse buckets and, within budget, exact residual solution sets."""
    if max_trials < 0:
        raise ValueError("trial budget must be nonnegative")
    radix, states = viable_prefixes(number, left_width, right_width, cut)
    trials = sum(1 + min(s.left_high[1] - s.left_high[0], s.right_high[1] - s.right_high[0])
                 for s in states)
    report = dict(
        cut=cut, residue_pairs=1 << max(0, cut - 1), interval_survivors=len(states),
        quotient_buckets=len({s.quotient for s in states}), oracle_trials=trials,
        live_prefixes=None, distinct_nonempty_suffix_sets=None, unsafe_quotient_merge=None,
    )
    report["operand_swap_classes"] = (len({tuple(sorted((s.left_low, s.right_low))) for s in states})
                                    if left_width == right_width else len(states))
    if trials > max_trials:
        return report
    groups = {}
    signatures = set()
    live = 0
    for state in states:
        signature = _completions(state, radix)
        if signature:
            signatures.add(signature)
            live += 1
        first, first_signature = groups.setdefault(state.quotient, (state, signature))
        if first_signature != signature and report["unsafe_quotient_merge"] is None:
            report["unsafe_quotient_merge"] = dict(quotient=state.quotient, prefixes=(
                (first.left_low, first.right_low), (state.left_low, state.right_low),
            ), suffix_sets=(first_signature, signature))
    report.update(live_prefixes=live, distinct_nonempty_suffix_sets=len(signatures))
    return report
