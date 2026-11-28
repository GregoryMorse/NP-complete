"""Independent, deliberately slow truth-table oracles for bounded verification."""

from itertools import product
from typing import Iterator

from .model import Assignment, CNF


def brute_models(problem: CNF) -> Iterator[Assignment]:
    # Deliberately do not call the production solver's normalization/propagation.
    for bits in product((False, True), repeat=problem.nvars):
        satisfied = True
        for clause in problem.clauses:
            if not any((bits[lit - 1] if lit > 0 else not bits[-lit - 1]) for lit in clause):
                satisfied = False
                break
        if satisfied:
            yield bits


def brute_count(problem: CNF) -> int:
    return sum(1 for _ in brute_models(problem))


def all_normalized_cnfs(nvars: int) -> Iterator[CNF]:
    """Every set of non-tautological clauses, including the empty clause.

    There are 3**nvars possible clauses and 2**(3**nvars) formulas.
    Clause order/repetitions and tautologies are tested separately.
    """
    clauses = tuple(
        tuple(sign * (i + 1) for i, sign in enumerate(signs) if sign)
        for signs in product((-1, 0, 1), repeat=nvars)
    )
    for mask in range(1 << len(clauses)):
        yield CNF(nvars, tuple(c for i, c in enumerate(clauses) if mask & (1 << i)))
