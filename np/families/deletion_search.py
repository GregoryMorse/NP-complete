"""Disjoint obstruction branches, free completions and component polynomials."""

from itertools import combinations
from math import comb
from .obstructions import cycle, variable_components
from .deletion_views import cover_view
from .independent_sets import multiply


def indices(mask):
    while mask:
        bit = mask & -mask
        mask ^= bit
        yield bit.bit_length() - 1


class Engine:
    def __init__(self, p):
        self.problem = p
        self.cycles = {}

    def obstruction(self, active):
        if active not in self.cycles:
            self.cycles[active] = cycle(self.problem, active)
        return self.cycles[active]

    def children(self, active, undecided, obstruction):
        earlier = 0
        result = []
        for v in obstruction:
            bit = 1 << v
            if undecided & bit:
                result.append((active & ~bit, undecided & ~earlier & ~bit))
                earlier |= bit
        return tuple(result)

    def polynomial(self, group, budget):
        cache = {}
        actions = {}
        stack = [(group, group)]
        while stack:
            state = stack[-1]
            if state in cache:
                stack.pop()
                continue
            active, undecided = state
            left = budget - (group & ~active).bit_count()
            if left < 0:
                cache[state] = (0,)
                continue
            if state not in actions:
                obstruction = self.obstruction(active)
                if not obstruction:
                    free = undecided.bit_count()
                    cache[state] = tuple(
                        comb(free, j) for j in range(min(free, left) + 1)
                    )
                    continue
                children = self.children(active, undecided, obstruction)
                if not children:
                    cache[state] = (0,)
                    continue
                actions[state] = children
            missing = tuple(child for child in actions[state] if child not in cache)
            if missing:
                stack.extend(missing)
                continue
            result = [0] * (min(undecided.bit_count(), left) + 1)
            for child in actions[state]:
                for j, value in enumerate(cache[child], 1):
                    if j < len(result):
                        result[j] += value
            cache[state] = tuple(result)
        return cache[group, group]

    def models(self):
        p = self.problem
        full = (1 << p.slots) - 1
        stack = [(full, full)]
        while stack:
            active, undecided = stack.pop()
            deleted = full & ~active
            left = p.threshold - deleted.bit_count()
            if left < 0:
                continue
            obstruction = self.obstruction(active)
            if not obstruction:
                free = tuple(indices(undecided))
                for size in range(min(len(free), left) + 1):
                    for chosen in combinations(free, size):
                        selection = deleted | sum(1 << v for v in chosen)
                        yield tuple(bool(selection & (1 << v)) for v in range(p.slots))
            else:
                stack.extend(reversed(self.children(active, undecided, obstruction)))


def models(p):
    if p.threshold < 0:
        return iter(())
    view = cover_view(p)
    return view.models(p.threshold) if view else Engine(p).models()


def count(p):
    if p.threshold < 0:
        return 0
    full = (1 << p.slots) - 1
    engine = Engine(p)
    if not engine.obstruction(full):
        return sum(comb(p.slots, j) for j in range(min(p.slots, p.threshold) + 1))
    view = cover_view(p)
    if view:
        return view.count(p.threshold)
    free = 0
    cyclic = []
    for group in variable_components(p):
        if engine.obstruction(group):
            cyclic.append(group)
        else:
            free |= group
    nfree = free.bit_count()
    result = tuple(comb(nfree, j) for j in range(min(nfree, p.threshold) + 1))
    for group in cyclic:
        result = multiply(result, engine.polynomial(group, p.threshold))[
            : p.threshold + 1
        ]
        if not any(result):
            return 0
    return sum(result)
