"""Graceful tree machine tests (run: python3 cryptids/test_graceful.py).

1. Every accepted (tree, labeling) is decoded: for n = 2..5 they are exactly the reference's
   (every tree in order, each with its first graceful labeling); at each, row i's e is i and
   its d is |L_i - L_(i - r_i)|.
2. Positive control: treating graceful labelings as failures, it halts once the first tree's
   labelings are spent, logically and compiled + golfed.
3. The exported 2-symbol machine never halts within its budget.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE, os.path.join(HERE, '..', 'native')]
import graceful as G


def decode(tape):
    s = ''.join(tape.get(i, 'B') for i in range(min(tape), max(tape) + 1)).strip('B')
    parts = s.split('M')
    n, rows = len(parts[1]), parts[2:]
    assert parts[0] == '' and len(rows) == n, s
    out = []
    for i, row in enumerate(rows):
        gs = [row[1 + 5 * k:6 + 5 * k] for k in range(n - 1)]
        assert len(row) == 1 + 5 * (n - 1), s
        field = lambda j: sum(int(x[j]) for x in gs)
        for j in (1, 2, 3, 4):                    # thermometer codes
            bits = ''.join(x[j] for x in gs)
            assert '01' not in bits, (i, j, s)
        out.append((field(1), field(2), field(3), field(4)))
    return n, out


def run(maxn=5, never=False, steps=10 ** 10):
    g, halts = G.graceful(never=never)
    tape, h, q, prev, log = {}, 0, g.start, None, []
    for _ in range(steps):
        if q == 'GRn' and prev == 'DN2':
            n, rows = decode(tape)
            if n > maxn:
                return log, False
            L = tuple(x[0] for x in rows)
            r = tuple(x[3] for x in rows[1:])
            for i, (v, d, e, ri) in enumerate(rows):
                assert e == i and d == (abs(v - L[i - ri]) if i else 0), (n, rows)
            log.append((n, r, L))
        sym = tape.get(h, 'B')
        tr = g.d.get((q, sym))
        if tr is None:
            assert (q, sym) in halts, (q, sym)
            return log, True
        prev = q
        tape[h], mv, q = tr
        h += 1 if mv == 'R' else -1
    raise AssertionError('step budget')


def test_logical():
    log, halted = run(maxn=5)
    want = G.events(5)
    assert not halted and log == want, (log[-3:], want[len(log) - 1:][:3])


def test_oracle():
    log, halted = run(never=True)
    assert halted and log == []


def test_golfed_oracle():
    import compile42
    import tm
    g, halts = G.graceful(never=True)
    T, s, _, _ = compile42.compile_sides(g, halts=halts)
    T2, s2, _ = tm.golf(T, s, budget=20_000, seeds=2)
    tape, h, q = {}, 0, s2
    for _ in range(50_000_000):
        a = T2[q][tape.get(h, 0)]
        assert a is not None, 'reached a don\'t-care'
        if a == tm.HALT:
            return
        tape[h], mv, q = a
        h += 1 if mv == 'R' else -1
    raise AssertionError('no halt')


def test_export(steps=20_000_000):
    rows = open(os.path.join(HERE, '..', 'machines', 'graceful_native.txt')).read().strip()
    act = lambda x: None if x == '---' else (int(x[0]), x[1], int(x[2:]))
    T = [[act(x) for x in r.split(',')] for r in rows.split('_')]
    tape, h, q = {}, 0, 0
    for _ in range(steps):
        a = T[q][tape.get(h, 0)]
        assert a is not None, 'halted'
        tape[h], mv, q = a
        h += 1 if mv == 'R' else -1


if __name__ == '__main__':
    test_oracle()
    test_logical()
    test_golfed_oracle()
    if os.path.exists(os.path.join(HERE, '..', 'machines', 'graceful_native.txt')):
        test_export()
    print('graceful ok')
