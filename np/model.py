"""Declared variable universes matter: an unused Boolean still doubles #SAT."""

from dataclasses import dataclass
from typing import Iterable

Assignment = tuple[bool, ...]
Clause = tuple[int, ...]


@dataclass(frozen=True)
class CNFSize:
    variables: int
    clauses: int
    literals: int


@dataclass(frozen=True)
class CNF:
    """Signed literals 1..nvars; empty conjunction=True, empty clause=False.

    Retain repetitions and tautologies so raw construction counts remain exact.
    Solvers may normalize their own private representation.
    """

    nvars: int
    clauses: tuple[Clause, ...]
    width_bound: int | None = None

    def __post_init__(self) -> None:
        if type(self.nvars) is not int or self.nvars < 0:
            raise ValueError("nvars must be a nonnegative integer")
        object.__setattr__(self, "clauses", tuple(tuple(c) for c in self.clauses))
        if self.width_bound is not None:
            if type(self.width_bound) is not int or self.width_bound < 0:
                raise ValueError("width_bound must be a nonnegative integer or None")
            if any(len(c) > self.width_bound for c in self.clauses):
                raise ValueError("clause exceeds declared width bound")
        if any(type(lit) is not int or lit == 0 or abs(lit) > self.nvars
               for clause in self.clauses for lit in clause):
            raise ValueError("literals must be nonzero integers within 1..nvars")

    @classmethod
    def from_clauses(cls, clauses: Iterable[Iterable[int]], *, nvars: int) -> "CNF":
        return cls(nvars, tuple(tuple(c) for c in clauses))

    @property
    def size(self) -> CNFSize:
        return CNFSize(self.nvars, len(self.clauses), sum(map(len, self.clauses)))

    @property
    def parameters(self) -> dict:
        return {"n": self.nvars, "m": len(self.clauses),
                "k": max(map(len, self.clauses), default=0),
                "k_bound": self.width_bound,
                "L": sum(map(len, self.clauses)),
                "variable_id_bits": max(1, self.nvars.bit_length()),
                "witness_bits": self.nvars}

    @property
    def is_3cnf(self) -> bool:
        """Here 3-CNF means width AT MOST three, including empty clauses."""
        return all(len(c) <= 3 for c in self.clauses)

    def accepts(self, assignment: Assignment) -> bool:
        if len(assignment) != self.nvars or any(type(x) is not bool for x in assignment):
            return False
        return all(any(assignment[abs(lit) - 1] == (lit > 0) for lit in clause)
                   for clause in self.clauses)
