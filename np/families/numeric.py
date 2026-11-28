"""Indexed subset sum, knapsack and positive unordered partition."""

from functools import lru_cache
from dataclasses import dataclass
from np.classic import _bits
from .common import Profile, unsigned


@dataclass(frozen=True)
class SubsetSum(Profile):
    items: tuple
    target: int
    item_bits: int
    target_bits: int

    def __post_init__(self):
        object.__setattr__(self, "items", tuple(self.items))
        unsigned(self.items, self.item_bits)
        unsigned((self.target,), self.target_bits)

    @property
    def parameters(self):
        return dict(
            n=len(self.items),
            T=self.target,
            b_a=self.item_bits,
            b_T=self.target_bits,
            integer_payload_bits=len(self.items) * self.item_bits + self.target_bits,
            witness_bits=len(self.items),
            indexed_items=True,
        )

    def accepts(self, w):
        return (
            _bits(w, len(self.items))
            and sum(a for a, b in zip(self.items, w) if b) == self.target
        )


@dataclass(frozen=True)
class Knapsack(Profile):
    weights: tuple
    profits: tuple
    capacity: int
    goal: int
    weight_bits: int
    profit_bits: int
    capacity_bits: int
    goal_bits: int

    def __post_init__(self):
        object.__setattr__(self, "weights", tuple(self.weights))
        object.__setattr__(self, "profits", tuple(self.profits))
        if len(self.weights) != len(self.profits):
            raise ValueError("item dimensions")
        for values, bits in (
            (self.weights, self.weight_bits),
            (self.profits, self.profit_bits),
            ((self.capacity,), self.capacity_bits),
            ((self.goal,), self.goal_bits),
        ):
            unsigned(values, bits)

    @property
    def parameters(self):
        return dict(
            n=len(self.weights),
            W=self.capacity,
            P=self.goal,
            b_w=self.weight_bits,
            b_p=self.profit_bits,
            b_W=self.capacity_bits,
            b_P=self.goal_bits,
            integer_payload_bits=len(self.weights)
            * (self.weight_bits + self.profit_bits)
            + self.capacity_bits
            + self.goal_bits,
            witness_bits=len(self.weights),
            indexed_items=True,
        )

    def accepts(self, w):
        return (
            _bits(w, len(self.weights))
            and sum(a for a, b in zip(self.weights, w) if b) <= self.capacity
            and sum(a for a, b in zip(self.profits, w) if b) >= self.goal
        )


@dataclass(frozen=True)
class Partition(Profile):
    items: tuple
    item_bits: int

    def __post_init__(self):
        object.__setattr__(self, "items", tuple(self.items))
        unsigned(self.items, self.item_bits)
        if any(a == 0 for a in self.items):
            raise ValueError("partition items are positive")

    @property
    def parameters(self):
        return dict(
            n=len(self.items),
            b_a=self.item_bits,
            integer_payload_bits=len(self.items) * self.item_bits,
            witness_bits=len(self.items),
            indexed_items=True,
            complementation="quotiented_first_false",
            empty_partition="one_witness",
        )

    def accepts(self, w):
        return (
            _bits(w, len(self.items))
            and (not w or not w[0])
            and 2 * sum(a for a, b in zip(self.items, w) if b) == sum(self.items)
        )


def _prepared(problem):
    """Branch in descending magnitude, retaining original indexed witnesses."""
    if isinstance(problem, Partition):
        total = sum(problem.items)
        if total % 2:
            return None
        values = problem.items
        positions = tuple(range(1, len(values)))
        capacity = total // 2
        goal = 0
        profits = None
    elif isinstance(problem, SubsetSum):
        values = problem.items
        positions = tuple(range(len(values)))
        capacity = problem.target
        goal = 0
        profits = None
    elif isinstance(problem, Knapsack):
        values = problem.weights
        positions = tuple(range(len(values)))
        capacity = problem.capacity
        goal = problem.goal
        profits = problem.profits
        if values == profits:
            if goal > capacity:
                return None
            if goal == capacity:
                profits = None
                goal = 0
    else:
        raise TypeError("numeric-family instance required")
    order = tuple(
        sorted(
            positions,
            key=lambda i: (-values[i], -(profits[i] if profits is not None else 0), i),
        )
    )
    items = tuple(values[i] for i in order)
    gains = None if profits is None else tuple(profits[i] for i in order)
    suffix = [0] * (len(items) + 1)
    divisors = [0] * (len(items) + 1)
    upper = [0] * (len(items) + 1)
    from math import gcd

    for i in reversed(range(len(items))):
        suffix[i] = suffix[i + 1] + items[i]
        divisors[i] = gcd(items[i], divisors[i + 1])
        if gains is not None:
            upper[i] = upper[i + 1] + gains[i]
    return len(values), order, items, gains, capacity, goal, suffix, divisors, upper


def numeric_models(problem):
    prepared = _prepared(problem)
    if prepared is None:
        return
    n, order, items, gains, capacity, goal, suffix, divisors, upper = prepared
    values = [False] * n

    def visit(i, left, needed):
        if left < 0:
            return
        if gains is None:
            if left > suffix[i] or divisors[i] and left % divisors[i]:
                return
        elif needed > upper[i]:
            return
        free = (gains is None and left == 0 and suffix[i] == 0) or (
            gains is not None and needed <= 0 and left >= suffix[i]
        )
        if free:
            from itertools import product

            for choices in product((False, True), repeat=len(order) - i):
                for v, b in zip(order[i:], choices):
                    values[v] = b
                yield tuple(values)
            return
        if i == len(items):
            if left == 0 if gains is None else needed <= 0:
                yield tuple(values)
            return
        values[order[i]] = False
        yield from visit(i + 1, left, needed)
        values[order[i]] = True
        yield from visit(
            i + 1,
            left - items[i],
            max(0, needed - gains[i]) if gains is not None else 0,
        )

    yield from visit(0, capacity, goal)


def count(problem):
    prepared = _prepared(problem)
    if prepared is None:
        return 0
    _, order, items, gains, capacity, goal, suffix, divisors, upper = prepared

    @lru_cache(None)
    def visit(i, left, needed):
        if left < 0:
            return 0
        if gains is None:
            if left > suffix[i] or divisors[i] and left % divisors[i]:
                return 0
            if left == 0 and suffix[i] == 0:
                return 1 << (len(order) - i)
        else:
            if needed > upper[i]:
                return 0
            if needed <= 0 and left >= suffix[i]:
                return 1 << (len(order) - i)
        if i == len(items):
            return int(left == 0 if gains is None else needed <= 0)
        return visit(i + 1, left, needed) + visit(
            i + 1,
            left - items[i],
            max(0, needed - gains[i]) if gains is not None else 0,
        )

    return visit(0, capacity, goal)
