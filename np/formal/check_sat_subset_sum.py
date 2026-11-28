"""Compare the typed SAT arithmetic bridge with the registered Python emitter."""

from itertools import product
import json

from np.formal.check_numeric_ilp import strict_equal
from np.model import CNF
from np.transforms.numeric import sat_sum_data, sat_to_subset_sum


def cases():
    rows = [row for k in range(3) for row in product((-2, -1, 1, 2), repeat=k)]
    all_eight = tuple(tuple(-i if mask & (1 << (i-1)) else i for i in range(1, 4)) for mask in range(8))
    yield from [(0, ()), (0, ((),)), (0, ((), ())), (1, ()), (1, ((-1,), (1,)))]
    yield 2, ()
    yield from ((2, (row,)) for row in rows)
    yield from ((2, pair) for pair in product(rows, repeat=2))
    yield from [(3, all_eight), (3, all_eight[:7]), (16, ()), (128, ((1, -1),))]
    for k in (3, 4, 5, 7, 8, 9, 16, 17, 32, 33):
        yield 2, ((1,)*k, (-1, 2))
        yield 2, ((-1,)*k,)


def bits(code, n):
    return tuple(bool(code & (1 << i)) for i in range(n))


def code(bits_):
    return sum(1 << i for i, selected in enumerate(bits_) if selected)


def check(text):
    records = json.loads(text)
    profiles = tuple(cases())
    assert len(records) == len(profiles)
    stats = dict(profiles=len(profiles), complete_profiles=0, source_complete_only=0,
                 cost_only=0, source_worlds=0, target_worlds=0,
                 forward_inverse_pairs=0, reverse_inverse_pairs=0, three_sat_profiles=0)
    for record, (n, rows) in zip(records, profiles):
        source = CNF(n, rows)
        reduction = sat_to_subset_sum(source)
        target = reduction.target
        items, goal, q, base = sat_sum_data(source)
        expected = dict(n=n, clauses=[list(row) for row in rows],
                        items=list(items), target=goal, item_bits=target.item_bits,
                        target_bits=target.target_bits, q=q, base=base)
        assert target.items == items and target.target == goal
        assert len(items) == 2*n + len(rows)*q
        assert max(target.item_bits, target.target_bits) <= max(1, (q+2)*(n+len(rows)))
        if source.is_3cnf:
            alias = sat_to_subset_sum(source, source_id='3sat')
            assert alias.target == target
            stats['three_sat_profiles'] += 1
        source_rows = []
        images = set()
        if n <= 8:
            for u in range(2**n):
                w = bits(u, n)
                if source.accepts(w):
                    v = reduction.encode(w)
                    assert target.accepts(v) and reduction.decode(v) == w
                    if source.is_3cnf:
                        assert alias.encode(w) == v and alias.decode(v) == w
                    images.add(code(v))
                    source_rows.append([u, code(v), u])
                    stats['forward_inverse_pairs'] += 1
                else:
                    source_rows.append([u])
        target_rows = []
        if len(items) <= 10:
            observed = set()
            for v in range(2**len(items)):
                w = bits(v, len(items))
                valid = sum(a for a, selected in zip(items, w) if selected) == goal
                assert target.accepts(w) == valid
                if valid:
                    u = reduction.decode(w)
                    assert source.accepts(u) and reduction.encode(u) == w
                    observed.add(v)
                    target_rows.append([v, code(u), v])
                    stats['reverse_inverse_pairs'] += 1
                else:
                    target_rows.append([v])
            assert observed == images
            stats['complete_profiles'] += 1
        elif source_rows:
            stats['source_complete_only'] += 1
        else:
            stats['cost_only'] += 1
        strict_equal(record, dict(expected, source=source_rows, destination=target_rows))
        stats['source_worlds'] += len(source_rows)
        stats['target_worlds'] += len(target_rows)
    return stats
