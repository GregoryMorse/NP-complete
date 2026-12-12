"""Exact #SAT by cached DPLL with residual component decomposition."""

from collections import defaultdict
from functools import lru_cache
from math import prod

from .model import CNF, Clause
from .solvers import _choose, _condition, _normalize, _propagate


def _components(clauses):
    occurrences = defaultdict(list)
    for index, clause in enumerate(clauses):
        for literal in clause:
            occurrences[abs(literal)].append(index)
    unseen = set(range(len(clauses)))
    for start in range(len(clauses)):
        if start not in unseen:
            continue
        unseen.remove(start)
        pending = [start]
        component = []
        variables = []
        while pending:
            index = pending.pop()
            component.append(index)
            for literal in clauses[index]:
                variable = abs(literal)
                if variable not in occurrences:
                    continue
                variables.append(variable)
                for neighbor in occurrences.pop(variable):
                    if neighbor in unseen:
                        unseen.remove(neighbor)
                        pending.append(neighbor)
        yield tuple(clauses[index] for index in sorted(component)), tuple(sorted(variables))


def count_component_models(problem: CNF) -> int:
    """Count full assignments using a call-local cache and independent components."""
    @lru_cache(maxsize=None)
    def count(clauses: tuple[Clause, ...], remaining: tuple[int, ...]) -> int:
        assigned: dict[int, bool] = {}
        residual = _propagate(clauses, assigned)
        if residual is None:
            return 0
        free = tuple(variable for variable in remaining if variable not in assigned)
        if not residual:
            return 1 << len(free)
        components = tuple(_components(residual))
        if len(components) > 1:
            unused = len(free) - sum(len(variables) for _, variables in components)
            return (1 << unused) * prod(count(rows, variables) for rows, variables in components)
        variable = _choose(residual)
        remaining = tuple(other for other in free if other != variable)
        return sum(count(_condition(residual, lit), remaining) for lit in (-variable, variable))

    return count(_normalize(problem.clauses), tuple(range(1, problem.nvars + 1)))
