"""Exact Boolean bucket elimination in the maximum-score/count semiring.

Factor entries are (score, multiplicity). Products add scores and multiply
counts; elimination takes the maximum and adds counts on ties. A width cap
returns None before large tables are allocated, permitting a native fallback.
"""

from dataclasses import dataclass
from itertools import product


@dataclass(frozen=True)
class Factor:
    scope: tuple
    table: dict


@dataclass(frozen=True)
class Maximum:
    score: int
    count: int
    choices: tuple
    fixed: dict

    def assignments(self):
        records = tuple(reversed(self.choices))
        stack = [(0, dict(self.fixed))]
        while stack:
            i, state = stack.pop()
            if i == len(records):
                yield state
                continue
            variable, boundary, choices = records[i]
            key = tuple(state[v] for v in boundary)
            for value in reversed(choices[key]):
                stack.append((i + 1, state | {variable: value}))


def maximize(variables, factors, *, fixed=None, max_width=14):
    fixed = {} if fixed is None else dict(fixed)
    variables = set(variables) - set(fixed)
    conditioned = []
    for factor in factors:
        scope = tuple(v for v in factor.scope if v not in fixed)
        table = {}
        for values in product((0, 1), repeat=len(scope)):
            assignment = fixed | dict(zip(scope, values))
            table[values] = factor.table[tuple(assignment[v] for v in factor.scope)]
        conditioned.append(Factor(scope, table))
    factors = conditioned
    records = []
    while variables:

        def neighbors(v):
            return set().union(*(set(f.scope) for f in factors if v in f.scope)) - {v}

        variable = min(variables, key=lambda v: (len(neighbors(v)), v))
        bucket = [f for f in factors if variable in f.scope]
        boundary = tuple(sorted(neighbors(variable)))
        if len(boundary) > max_width:
            return None
        table = {}
        choices = {}
        for values in product((0, 1), repeat=len(boundary)):
            assignment = dict(zip(boundary, values))
            candidates = []
            for bit in (0, 1):
                assignment[variable] = bit
                score = 0
                ways = 1
                for factor in bucket:
                    contribution, count = factor.table[
                        tuple(assignment[v] for v in factor.scope)
                    ]
                    score += contribution
                    ways *= count
                candidates.append((score, ways))
            best = max(score for score, _ in candidates)
            choices[values] = tuple(
                bit for bit, (score, _) in enumerate(candidates) if score == best
            )
            table[values] = (
                best,
                sum(ways for score, ways in candidates if score == best),
            )
        records.append((variable, boundary, choices))
        factors = [f for f in factors if variable not in f.scope] + [
            Factor(boundary, table)
        ]
        variables.remove(variable)
    score = 0
    ways = 1
    for factor in factors:
        contribution, count = factor.table[()]
        score += contribution
        ways *= count
    return Maximum(score, ways, tuple(records), fixed)
