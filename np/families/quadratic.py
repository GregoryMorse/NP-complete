"""Sparse integer QUBO thresholds, with every qualifying vector counted."""

from dataclasses import dataclass
from itertools import product
from np.classic import _bits
from .common import Profile


def _signed(values, bits):
    if (
        type(bits) is not int
        or bits < 1
        or any(
            type(x) is not int or not -(1 << (bits - 1)) <= x < (1 << (bits - 1))
            for x in values
        )
    ):
        raise ValueError("signed integer outside declared width")


@dataclass(frozen=True)
class QUBO(Profile):
    nvars: int
    linear: tuple
    quadratic: tuple
    constant: int
    budget: int
    coefficient_bits: int
    constant_bits: int
    budget_bits: int

    def __post_init__(self):
        if type(self.nvars) is not int or self.nvars < 0:
            raise ValueError("nonnegative variable count required")
        linear = list(self.linear)
        if len(linear) != self.nvars:
            raise ValueError("linear dimensions")
        _signed(linear, self.coefficient_bits)
        pairs = {}
        for item in self.quadratic:
            if len(item) != 3:
                raise ValueError("quadratic entries are (i,j,coefficient)")
            i, j, a = item
            if any(type(v) is not int or not 0 <= v < self.nvars for v in (i, j)):
                raise ValueError("quadratic variable outside universe")
            _signed((a,), self.coefficient_bits)
            if i == j:
                linear[i] += a  # Boolean x_i squared equals x_i.
            else:
                key = tuple(sorted((i, j)))
                pairs[key] = pairs.get(key, 0) + a
        quadratic = tuple((i, j, a) for (i, j), a in sorted(pairs.items()) if a)
        _signed(linear, self.coefficient_bits)
        _signed((a for _, _, a in quadratic), self.coefficient_bits)
        _signed((self.constant,), self.constant_bits)
        _signed((self.budget,), self.budget_bits)
        object.__setattr__(self, "linear", tuple(linear))
        object.__setattr__(self, "quadratic", quadratic)

    @property
    def parameters(self):
        n, q = self.nvars, len(self.quadratic)
        b = max(1, (n - 1).bit_length())
        return dict(
            n=n,
            q=q,
            nnz_linear=sum(a != 0 for a in self.linear),
            b_A=self.coefficient_bits,
            constant=self.constant,
            b_constant=self.constant_bits,
            B=self.budget,
            b_B=self.budget_bits,
            integer_payload_bits=(n + q) * self.coefficient_bits
            + self.constant_bits
            + self.budget_bits,
            coordinate_payload_bits=2 * q * b,
            variable_id_bits=b,
            representation="sparse_unordered_pairs",
            witness_bits=n,
        )

    def value(self, w):
        return (
            self.constant
            + sum(a * x for a, x in zip(self.linear, w))
            + sum(a * w[i] * w[j] for i, j, a in self.quadratic)
        )

    def accepts(self, w):
        return _bits(w, self.nvars) and self.value(w) <= self.budget


def _state(p, fixed):
    remaining = tuple(i for i, value in enumerate(fixed) if value is None)
    exact = p.constant + sum(
        a * value for a, value in zip(p.linear, fixed) if value is not None
    )
    linear = dict(zip(remaining, (p.linear[i] for i in remaining)))
    lo = hi = 0
    scores = {i: abs(a) for i, a in linear.items()}
    for i, j, a in p.quadratic:
        x, y = fixed[i], fixed[j]
        if x is not None and y is not None:
            exact += a * x * y
        elif x is None and y is None:
            lo += min(0, a)
            hi += max(0, a)
            scores[i] += abs(a)
            scores[j] += abs(a)
        else:
            v, value = (i, y) if x is None else (j, x)
            linear[v] += a * value
    lower = exact + lo + sum(min(0, a) for a in linear.values())
    upper = exact + hi + sum(max(0, a) for a in linear.values())
    return remaining, lower, upper, scores


def models(p):
    def visit(fixed):
        free, lower, upper, scores = _state(p, fixed)
        if lower > p.budget:
            return
        if upper <= p.budget:
            for choices in product((False, True), repeat=len(free)):
                result = list(fixed)
                for i, value in zip(free, choices):
                    result[i] = value
                yield tuple(result)
            return
        i = max(free, key=lambda v: (scores[v], -v))
        for value in (False, True):
            child = list(fixed)
            child[i] = value
            yield from visit(tuple(child))

    yield from visit((None,) * p.nvars)


def count(p):
    def visit(fixed):
        free, lower, upper, scores = _state(p, fixed)
        if lower > p.budget:
            return 0
        if upper <= p.budget:
            return 1 << len(free)
        i = max(free, key=lambda v: (scores[v], -v))
        total = 0
        for value in (False, True):
            child = list(fixed)
            child[i] = value
            total += visit(tuple(child))
        return total

    return visit((None,) * p.nvars)
