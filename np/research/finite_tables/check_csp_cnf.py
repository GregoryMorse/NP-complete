"""Boundary and layout checks for the four registered CSP-to-CNF variants."""

from itertools import product
import json
from math import comb, prod
from pathlib import Path
import sys

from np.families.csp import FiniteCSP
from np.optimality.memory import limit_memory
from np.reductions import count_factor
from np.registry import build_reduction
from np.research.finite_tables.check_hidden_tables import hidden_inputs
from np.solvers import models


def sources():
    yield from hidden_inputs()
    for r in range(16):
        choices = tuple(product((2, 13), (7, 19)))
        selected = tuple(pair for i, pair in enumerate(choices) if r & (1 << i))
        yield FiniteCSP(((2, 13), (7, 19)), (((1, 0), tuple((b, a) for a, b in selected)),))
    yield FiniteCSP(((1, 2, 3, 4, 2**128 - 1),), (((0,), ((1,), (2,), (3,), (4,))),))
    yield FiniteCSP(((1,), (8,), (19,)), (((0, 1, 2), ((1, 8, 19),)),))


def fixtures():
    for p in sources():
        for kind in ("finite-csp", "binary-csp"):
            if kind == "binary-csp" and any(len(scope) > 2 for scope, _ in p.tables):
                continue
            instance = FiniteCSP(p.domains, p.tables, kind)
            for destination in ("sat", "3sat"):
                yield instance, destination


def cost(p, narrow):
    if any(not d for d in p.domains) or any(not rows for _, rows in p.tables):
        return 0, 1, 0
    domain_sizes = tuple(map(len, p.domains))
    d = sum(domain_sizes)
    constraints = [(len(s), len(rows)) for s, rows in p.tables
                   if len(rows) != prod(len(p.domains[v]) for v in s)]
    ands = sum(count * (arity - 1) for arity, count in constraints)
    pairs = sum(comb(size, 2) for size in domain_sizes)
    ors = (sum(max(0, k-3) for k in (*domain_sizes, *(count for _, count in constraints)))
           if narrow else 0)
    return (d + ands + ors, len(domain_sizes) + pairs + 3*(ands + ors) + len(constraints),
            d + 2*pairs + 7*ands + 6*ors + sum(count for _, count in constraints))


def rendered(w):
    return [int(b) for b in w]


def check(output=None, lean_width=12):
    profiles = list(fixtures())
    observed = ([json.loads(line) for line in output.splitlines()]
                if output is not None else [None] * len(profiles))
    assert len(profiles) == len(observed)
    stats = dict(profiles=len(profiles), source_worlds=0, inverse_pairs=0, cnf_models=0,
                 complete_target_profiles=0, exhaustive_target_worlds=0)
    if output is not None:
        stats["cross_language_full_target_profiles"] = 0
        stats["cross_language_target_worlds"] = 0
    for (p, destination), recorded in zip(profiles, observed):
        narrow = destination == "3sat"
        reduction = build_reduction(f"C09-{p.kind}-{destination}", p)
        q = reduction.target
        vector = (q.nvars, len(q.clauses), sum(map(len, q.clauses)))
        assert vector == cost(p, narrow) and reduction.predicted_size == q.size
        assert not narrow or q.is_3cnf
        assert count_factor(reduction) == 1
        direct = []
        for w in product(*p.domains):
            if p.accepts(w):
                image = reduction.encode(w)
                assert q.accepts(image) and reduction.decode(image) == w
                direct.append([list(w), rendered(image), list(w)])
        targets = list(models(q))
        inverse = []
        for w in targets:
            original = reduction.decode(w)
            assert p.accepts(original) and reduction.encode(original) == w
            inverse.append([rendered(w), list(original), rendered(w)])
        assert sorted([t, s, t] for s, t, _ in direct) == sorted(inverse)
        complete = q.nvars <= 12
        if complete:
            brute = {tuple(map(bool, w)) for w in product((0, 1), repeat=q.nvars) if q.accepts(tuple(map(bool, w)))}
            assert brute == set(targets)
        if recorded is not None:
            n, rows, data, reverse, ran_complete = recorded
            lean_complete = q.nvars <= lean_width
            assert n == q.nvars and tuple(map(tuple, rows)) == q.clauses
            assert sorted(data) == sorted(direct)
            assert ran_complete is lean_complete and sorted(reverse) == (sorted(inverse) if lean_complete else [])
            stats["cross_language_full_target_profiles"] += lean_complete
            if lean_complete:
                stats["cross_language_target_worlds"] += 2**q.nvars
        stats["source_worlds"] += prod(map(len, p.domains))
        stats["inverse_pairs"] += len(direct)
        stats["cnf_models"] += len(targets)
        if complete:
            stats["complete_target_profiles"] += 1
            stats["exhaustive_target_worlds"] += 2**q.nvars
    return stats


if __name__ == "__main__":
    limit_memory(180)
    if len(sys.argv) > 1 and sys.argv[1] == "inputs":
        data = [[p.domains, [p.tables, target == "3sat"]] for p, target in fixtures()]
        Path(sys.argv[2]).write_text(json.dumps(data), encoding="utf-8")
    else:
        output = Path(sys.argv[1]).read_text(encoding="utf-8") if len(sys.argv) > 1 else None
        print(check(output, int(sys.argv[2]) if len(sys.argv) > 2 else 12))
