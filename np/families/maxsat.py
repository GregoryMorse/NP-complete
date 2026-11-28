"""Full-assignment MaxSAT and weighted partial MaxSAT."""

from np.model import CNF
from dataclasses import dataclass
from np.classic import _bits, signed_bits
from .common import Profile, unsigned


@dataclass(frozen=True)
class MaxSAT(Profile):
    cnf: CNF
    threshold: int

    def __post_init__(self):
        if type(self.threshold) is not int:
            raise ValueError("signed integer threshold required")

    @property
    def parameters(self):
        return self.cnf.parameters | dict(
            q=self.threshold, b_q=signed_bits((self.threshold,))
        )

    def accepts(self, w):
        return (
            _bits(w, self.cnf.nvars)
            and sum(any(w[abs(x) - 1] == (x > 0) for x in c) for c in self.cnf.clauses)
            >= self.threshold
        )


@dataclass(frozen=True)
class WeightedMaxSAT(Profile):
    cnf: CNF
    weights: tuple
    hard: tuple
    budget: int
    weight_bits: int
    budget_bits: int

    def __post_init__(self):
        object.__setattr__(self, "weights", tuple(self.weights))
        object.__setattr__(self, "hard", tuple(self.hard))
        if len(self.weights) != len(self.cnf.clauses) or not _bits(
            self.hard, len(self.weights)
        ):
            raise ValueError("clause weights/hard flags dimensions")
        unsigned(self.weights, self.weight_bits)
        unsigned((self.budget,), self.budget_bits)

    @property
    def parameters(self):
        return self.cnf.parameters | dict(
            B=self.budget,
            b_w=self.weight_bits,
            b_B=self.budget_bits,
            m_h=sum(self.hard),
            m_s=len(self.hard) - sum(self.hard),
            integer_payload_bits=len(self.weights) * (self.weight_bits + 1)
            + self.budget_bits,
        )

    def accepts(self, w):
        if not _bits(w, self.cnf.nvars):
            return False
        values = [any(w[abs(x) - 1] == (x > 0) for x in c) for c in self.cnf.clauses]
        return (
            all(value for value, hard in zip(values, self.hard) if hard)
            and sum(
                a
                for a, value, hard in zip(self.weights, values, self.hard)
                if not hard and not value
            )
            <= self.budget
        )


def maxsat_models(p):
    f = p.cnf
    values = [None] * f.nvars

    def visit(i):
        statuses = []
        for c in f.clauses:
            if any(
                values[abs(x) - 1] is not None and values[abs(x) - 1] == (x > 0)
                for x in c
            ):
                statuses.append(True)
            elif any(values[abs(x) - 1] is None for x in c):
                statuses.append(None)
            else:
                statuses.append(False)
        if isinstance(p, MaxSAT):
            if sum(s is not False for s in statuses) < p.threshold:
                return
        else:
            if any(h and s is False for h, s in zip(p.hard, statuses)):
                return
            if (
                sum(
                    a
                    for a, h, s in zip(p.weights, p.hard, statuses)
                    if not h and s is False
                )
                > p.budget
            ):
                return
        if i == f.nvars:
            yield tuple(values)
            return
        for b in (False, True):
            values[i] = b
            yield from visit(i + 1)
        values[i] = None

    yield from visit(0)
