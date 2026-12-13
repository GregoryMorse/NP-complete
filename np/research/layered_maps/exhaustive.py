"""Additional slow inventory tests. Run python -Bum np.research.layered_maps.exhaustive.

This check runs separately from the Lean receipt and the standard suite.
Every ternary truth table and every pair of overlapping binary tables is
tested with all possible doubled layers. Every subset of the eight signed
3SAT clauses also travels through each actual prefix with the default layer.
"""

from collections import Counter
from itertools import product

from np.families.csp import FiniteCSP
from np.families.graph_maps import models, count, KINDS
from np.model import CNF
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import encode_with_tag, decode_with_tag, count_factor, recover_count
from np.registry import registry
from np.research.layered_maps import routes
from np.routing import build_path, route_registry
from np.tests.test_layered_maps import variants, sources
from np.transforms.graph_maps import csp_to_compact_map


def relation(scope, mask):
    rows = product((0, 1), repeat=len(scope))
    return scope, tuple(row for i, row in enumerate(rows) if mask >> i & 1)


def tables():
    bits = ((0, 1),)*3
    for mask in range(256):
        yield FiniteCSP(bits, (relation((2, 0, 1), mask),))
    for a, b in product(range(16), repeat=2):
        yield FiniteCSP(bits, (relation((2, 1), a), relation((1, 0), b)), 'binary-csp')


def inventory(r, contract, xs, stats):
    d = 1+int(contract == 'strict_division')
    assert count_factor(r) == d
    ys = tuple(models(r.target))
    assert count(r.target) == len(ys) == d*len(xs)
    assert recover_count(r, len(ys)) == len(xs)
    pairs = set(product(xs, range(d)))
    assert {encode_with_tag(r, x, b) for x, b in pairs} == set(ys)
    assert {decode_with_tag(r, y) for y in ys} == pairs
    assert len(set(ys)) == len(ys)
    stats['inventories'] += 1
    stats['maps'] += len(ys)


def check_tables():
    stats = Counter()
    for p in tables():
        xs = sources(p)
        stats['instances'] += 1
        stats['negative'] += not xs
        old = routes.vector(csp_to_compact_map(p, source_id=p.kind).target)
        spec = routes.plan(p)
        strict = [spec.dimensions(i) for i in range(len(spec.sizes))]
        if strict:
            assert set(spec.frontier()) == {
                i for i, x in enumerate(strict)
                if not any(y != x and all(a <= b for a, b in zip(y, x)) for y in strict)}
        for contract, layer in variants(p):
            for kind in KINDS:
                r = routes.build(p, kind, contract=contract, layer=layer)
                if contract != 'strict_division':
                    assert all(a <= b for a, b in zip(routes.vector(r.target), old))
                inventory(r, contract, xs, stats)
    assert stats == Counter(instances=512, negative=50, inventories=9510, maps=48336)
    return stats


def check_clauses():
    rows = [r for r in routes.consumers(registry(), route_registry()) if r['source'] == '3sat']
    assert len(rows) == 3 and {row['target'] for row in rows} == set(KINDS)
    clauses = tuple(tuple(i*s for i, s in enumerate(signs, 1))
                    for signs in product((1, -1), repeat=3))
    stats = Counter()
    for mask in range(256):
        p = CNF(3, tuple(clause for i, clause in enumerate(clauses) if mask >> i & 1))
        xs = [w for w in product((False, True), repeat=3) if p.accepts(w)]
        # Each clause excludes a different word.
        assert len(xs) == 8-mask.bit_count()
        stats['instances'] += 1
        stats['negative'] += not xs
        for row in rows:
            before = build_path('3sat', row['prefix'], p)
            for contract in routes.CONTRACTS:
                r = routes.through_prefix(before, row['target'], contract=contract)
                inventory(r, contract, xs, stats)
        if mask % 64 == 63:
            print('3SAT masks checked', mask+1, flush=True)
    assert stats == Counter(instances=256, negative=1, inventories=2304, maps=12288)
    return stats


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required for exhaustive checks')
    limit_memory(450)
    print('CSP', check_tables(), flush=True)
    print('3SAT', check_clauses(), flush=True)
    print('Peak bytes', peak_memory())
