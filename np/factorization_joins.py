"""Adaptive joins of exact multiplier-window projections."""

from dataclasses import dataclass, replace

from .factorization_carries import _column_bounds, _masks, _validate, factor_bits
from .factorization_windows import MAX_WINDOW_COLUMNS, _carry_envelopes, _range_mask, _unknown_support, _window_totals
from .model import Clause


@dataclass(frozen=True)
class CarryJoinDeductions:
    clauses: tuple[Clause, ...]
    boundaries: int
    projections: int
    refinements: int
    removed_carries: int
    joint_blockers: int


def _project_carries(totals, radix, digit, outer, allowed, *, incoming):
    """Project one window onto a choice of its incoming or outgoing carry."""
    outer_min, outer_max = outer
    longest = totals.bit_length() - 1
    projection = 0
    if incoming:
        # A fixed incoming carry restricts D to one residue modulo radix.
        blocks = longest // radix + 1
        residue_class = ((1 << (blocks * radix)) - 1) // ((1 << radix) - 1)
    while allowed:
        bit = allowed & -allowed
        carry = bit.bit_length() - 1
        if incoming:
            lower = radix * outer_min + digit - carry
            upper = radix * outer_max + digit - carry
            candidates = totals & (residue_class << ((digit - carry) % radix))
        else:
            lower = radix * carry + digit - outer_max
            upper = radix * carry + digit - outer_min
            candidates = totals
        if candidates & _range_mask(max(0, lower), min(longest, upper)):
            projection |= bit
        allowed ^= bit
    return projection


def _shared_wires(left, right, start, boundary, stop):
    total = len(left) + len(right)
    unknown = tuple(ones ^ possible for ones, possible in map(_masks, (left, right)))
    first = set(_unknown_support(start, boundary, left, right, unknown, total))
    second = set(_unknown_support(boundary, stop, left, right, unknown, total))

    def rank(wire):
        index = wire - 1
        if index < len(left):
            return min(index, len(left) - 1 - index), wire
        index -= len(left)
        return min(index, len(right) - 1 - index), wire

    return sorted(first & second, key=rank)


def _sample_boundaries(size, count):
    if count == 1:
        return (size // 2,)
    return tuple(1 + i * (size - 2) // (count - 1) for i in range(count))


def _learn_boundary(number, left, right, envelope, boundary, columns, max_anchors, budget):
    """Split on a shared bit only when the split reduces a carry support."""
    start = max(0, boundary - columns)
    stop = min(len(envelope) - 1, boundary + columns)
    left_radix, right_radix = 1 << (boundary - start), 1 << (stop - boundary)
    left_digit, right_digit = (number >> start) % left_radix, (number >> boundary) % right_radix
    projections = 0

    def evaluate(guard, allowed):
        nonlocal projections
        first, second = list(left), list(right)
        for literal in guard:
            index = abs(literal) - 1
            if index < len(left):
                first[index] = literal > 0
            else:
                second[index - len(left)] = literal > 0
        projections += 2
        left_totals = _window_totals(first, second, start, boundary - start)
        right_totals = _window_totals(first, second, boundary, stop - boundary)
        return (
            _project_carries(left_totals, left_radix, left_digit, envelope[start], allowed, incoming=False),
            _project_carries(right_totals, right_radix, right_digit, envelope[stop], allowed, incoming=True),
        )

    original = _range_mask(*envelope[boundary])
    a, b = evaluate((), original)
    common = a & b
    if not common:
        return CarryJoinDeductions(((),), 1, projections, 0, original.bit_count(), int(bool(a and b)))
    live = [((), common)]
    clauses = []
    refinements = joint = 0
    for wire in _shared_wires(left, right, start, boundary, stop):
        if refinements >= max_anchors or projections + 4 * len(live) > budget:
            break
        children, blocked = [], []
        narrower = False
        join_only = 0
        for guard, allowed in live:
            for literal in (-wire, wire):
                condition = (*guard, literal)
                a, b = evaluate(condition, allowed)
                overlap = a & b
                if overlap:
                    children.append((condition, overlap))
                else:
                    blocked.append(tuple(sorted((-x for x in condition), key=abs)))
                    join_only += bool(a and b)
                narrower |= overlap != allowed
        if not narrower:
            continue
        refinements += 1
        joint += join_only
        clauses.extend(blocked)
        live = children
        if not live:
            clauses = [()]
            break
    remaining = 0
    for _, mask in live:
        remaining |= mask
    return CarryJoinDeductions(tuple(clauses), 1, projections, refinements,
                               (common & ~remaining).bit_count(), joint)


def join_deductions(number, left, right, *, columns=4, max_boundaries=8, max_anchors=2, max_projections=128):
    """Learn blockers by joining local carry supports under shared bit assignments."""
    left, right = tuple(left), tuple(right)
    _validate(number, left, right)
    if not 1 <= columns <= MAX_WINDOW_COLUMNS or min(max_boundaries, max_anchors, max_projections) < 0:
        raise ValueError("join width must be one to eight and budgets must be nonnegative")
    if not left or not right:
        return CarryJoinDeductions(((),) if number else (), 0, 0, 0, 0, 0)
    bounds = tuple(_column_bounds(left, right))
    envelopes = _carry_envelopes(number, bounds)
    if envelopes is None:
        return CarryJoinDeductions(((),), 0, 0, 0, 0, 0)
    _, envelope = envelopes
    count = min(len(bounds) - 1, max_boundaries, max_projections // 2)
    if not count:
        return CarryJoinDeductions((), 0, 0, 0, 0, 0)
    clauses = {}
    scanned = projections = refinements = removed = joint = 0
    for boundary in _sample_boundaries(len(bounds), count):
        budget = (max_projections - projections) // (count - scanned)
        result = _learn_boundary(number, left, right, envelope, boundary, columns, max_anchors, budget)
        scanned += result.boundaries
        projections += result.projections
        refinements += result.refinements
        removed += result.removed_carries
        joint += result.joint_blockers
        if () in result.clauses:
            return CarryJoinDeductions(((),), scanned, projections, refinements, removed, joint)
        clauses.update((clause, None) for clause in result.clauses)
    return CarryJoinDeductions(tuple(clauses), scanned, projections, refinements, removed, joint)


def factor_join_deductions(number, left_width, right_width, *, columns, assumptions=(), **limits):
    """Derive globally valid blockers, guarding deductions made under assumptions."""
    if not 1 <= columns <= MAX_WINDOW_COLUMNS:
        raise ValueError("join width must be one to eight")
    left, right = (list(factor_bits(number, width)) for width in (left_width, right_width))
    assumptions = tuple(assumptions)
    if any(type(lit) is not int or not 1 <= abs(lit) <= left_width + right_width for lit in assumptions):
        raise ValueError("join assumptions must be signed primary operand literals")
    assigned = set(assumptions)
    if any(-lit in assigned for lit in assigned):
        return CarryJoinDeductions((), 0, 0, 0, 0, 0)
    guard = []
    for lit in sorted(assigned, key=abs):
        index = abs(lit) - 1
        word = left
        if index >= left_width:
            word, index = right, index - left_width
        if word[index] is None:
            word[index] = lit > 0
            guard.append(-lit)
        elif word[index] != (lit > 0):
            return CarryJoinDeductions(((-lit,),), 0, 0, 0, 0, 0)
    result = join_deductions(number, left, right, columns=columns, **limits)
    clauses = tuple(tuple(sorted((*guard, *clause), key=abs)) for clause in result.clauses)
    return replace(result, clauses=clauses)
