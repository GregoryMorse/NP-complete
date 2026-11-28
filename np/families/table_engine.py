"""Native finite-table propagation, branching and exact completion counts.

Domains are nonempty bitsets; tables contain explicit allowed value tuples.
Unused variables remain independent choices. No Boolean/CNF conversion occurs.
"""

from functools import lru_cache
from itertools import product


def _residual(domains, tables):
    if any(mask == 0 for mask in domains):
        return None
    domains = list(domains)
    while True:
        changed = False
        unresolved = []
        for scope, rows in tables:
            alive = tuple(
                row
                for row in rows
                if all(domains[v] & (1 << a) for v, a in zip(scope, row))
            )
            if not alive:
                return None
            for j, v in enumerate(scope):
                support = 0
                for row in alive:
                    support |= 1 << row[j]
                narrowed = domains[v] & support
                if narrowed != domains[v]:
                    domains[v] = narrowed
                    changed = True
            combinations = 1
            for v in scope:
                combinations *= domains[v].bit_count()
            if len(alive) != combinations:
                unresolved.append((scope, alive))
        if not changed:
            return tuple(domains), tuple(unresolved)


def _branch(domains, tables):
    scores = {}
    for scope, rows in tables:
        for v in scope:
            if domains[v].bit_count() > 1:
                scores[v] = scores.get(v, 0) + 1 / len(rows)
    return max(scores, key=lambda v: (scores[v], -v)) if scores else None


def _values(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def models(domains, tables):
    tables = tuple(tables)

    def visit(state):
        reduced = _residual(state, tables)
        if reduced is None:
            return
        state, unresolved = reduced
        v = _branch(state, unresolved)
        if v is None:
            yield from product(*(_values(mask) for mask in state))
            return
        for a in _values(state[v]):
            child = list(state)
            child[v] = 1 << a
            yield from visit(tuple(child))

    yield from visit(tuple(domains))


def count(domains, tables):
    tables = tuple(tables)

    @lru_cache(None)
    def visit(state):
        reduced = _residual(state, tables)
        if reduced is None:
            return 0
        state, unresolved = reduced
        v = _branch(state, unresolved)
        if v is None:
            total = 1
            for mask in state:
                total *= mask.bit_count()
            return total
        total = 0
        for a in _values(state[v]):
            child = list(state)
            child[v] = 1 << a
            total += visit(tuple(child))
        return total

    return visit(tuple(domains))
