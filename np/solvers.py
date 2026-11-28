"""Readable DPLL enumeration and memoized exact counting; not a SOTA claim.

No pure-literal assignment or symmetry breaking: those need counting-aware
reconstruction. All output witnesses assign the entire declared universe.
"""

from collections import Counter
from functools import lru_cache
from itertools import product
from typing import Iterator

from .model import Assignment, CNF, Clause


def _normalize(clauses: tuple[Clause, ...]) -> tuple[Clause, ...]:
    unique = set()
    for clause in clauses:
        literals = set(clause)
        if any(-lit in literals for lit in literals):
            continue
        unique.add(tuple(sorted(literals)))
    return tuple(sorted(unique))


def _condition(clauses: tuple[Clause, ...], literal: int) -> tuple[Clause, ...]:
    return _normalize(tuple(tuple(x for x in c if x != -literal)
                            for c in clauses if literal not in c))


def _propagate(clauses: tuple[Clause, ...], assigned: dict[int, bool]) -> tuple[Clause, ...] | None:
    """Input clauses are already conditioned on assigned; extend it in place."""
    while True:
        if () in clauses:
            return None
        unit = next((c[0] for c in clauses if len(c) == 1), None)
        if unit is None:
            return clauses
        assigned[abs(unit)] = unit > 0
        clauses = _condition(clauses, unit)


def _choose(clauses: tuple[Clause, ...]) -> int:
    occurrences = Counter(abs(lit) for c in clauses for lit in c)
    return min(occurrences, key=lambda v: (-occurrences[v], v))


def models(problem: CNF) -> Iterator[Assignment]:
    """Enumerate each satisfying full assignment exactly once."""
    def search(clauses: tuple[Clause, ...], assigned: dict[int, bool]) -> Iterator[Assignment]:
        residual = _propagate(clauses, assigned)
        if residual is None:
            return
        if not residual:
            free = tuple(v for v in range(1, problem.nvars + 1) if v not in assigned)
            for bits in product((False, True), repeat=len(free)):
                complete = assigned | dict(zip(free, bits))
                yield tuple(complete[v] for v in range(1, problem.nvars + 1))
            return
        variable = _choose(residual)
        for value in (False, True):
            literal = variable if value else -variable
            yield from search(_condition(residual, literal), assigned | {variable: value})

    yield from search(_normalize(problem.clauses), {})


def solve(problem: CNF) -> Assignment | None:
    """Return one full witness, or None for UNSAT (the empty tuple is a witness)."""
    return next(models(problem), None)


def count_models(problem: CNF) -> int:
    """Exact #SAT without enumerating models; cache is local to this call."""
    @lru_cache(maxsize=None)
    def count(clauses: tuple[Clause, ...], remaining: tuple[int, ...]) -> int:
        assigned: dict[int, bool] = {}
        residual = _propagate(clauses, assigned)
        if residual is None:
            return 0
        free = tuple(v for v in remaining if v not in assigned)
        if not residual:
            return 1 << len(free)
        variable = _choose(residual)
        next_free = tuple(v for v in free if v != variable)
        return sum(count(_condition(residual, lit), next_free) for lit in (-variable, variable))

    return count(_normalize(problem.clauses), tuple(range(1, problem.nvars + 1)))
