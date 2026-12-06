"""Hadamard machine tests (run: python3 cryptids/test_hadamard.py).

1. Every candidate is decoded when its first row pair is about to be compared: for n = 4 they
   are 0, 1, 2, ... as n^2-bit numbers up to the first Hadamard matrix (854), then for n = 8
   the matrix is all zeros and the counter runs on (500 candidates).
2. Positive control: started at the odd order 3 it halts once all 2^9 candidates have failed,
   logically and compiled + golfed.
3. The exported 2-symbol machine never halts within its budget.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE, os.path.join(HERE, '..', 'native')]
import hadamard as H


def decode(tape):
    s = ''.join(tape.get(i, 'B') for i in range(min(tape), max(tape) + 1)).strip('B')
    parts = s.split('M')
    assert parts[0] == '' and set(parts[1]) == {'1'}, s
    n, rows = len(parts[1]), parts[2:]
    assert len(rows) == n and all(len(r) == 2 * n + 1 for r in rows), s
    assert [r[0] for r in rows] == ['1', '1'] + ['0'] * (n - 2), s       # flags: rows 1, 2
    assert all(c == '0' for r in rows for c in r[2::2]), s                # no marks
    return n, [[int(c) for c in r[1::2]] for r in rows]


def run(n0=4, limit8=500, steps=10 ** 10):
    g, halts = H.hadamard(n0)
    tape, h, q, prev, seen = {}, 0, g.start, None, {}
    for _ in range(steps):
        if q == 'CA' and prev == 'SF4':
            n, rows = decode(tape)
            seen.setdefault(n, []).append(rows)
            if n == 8 and len(seen[8]) >= limit8:
                return seen, False
        sym = tape.get(h, 'B')
        tr = g.d.get((q, sym))
        if tr is None:
            assert (q, sym) in halts, (q, sym)
            return seen, True
        prev = q
        tape[h], mv, q = tr
        h += 1 if mv == 'R' else -1
    raise AssertionError('step budget')


def test_logical():
    seen, halted = run()
    first = H.first_hadamard(4, 1 << 16)
    assert first == 854 and not halted and sorted(seen) == [4, 8]
    assert seen[4] == list(H.candidates(4, first + 1))
    assert seen[8] == list(H.candidates(8, 500))


def test_oracle():
    seen, halted = run(n0=3)
    assert halted and list(seen) == [3] and seen[3] == list(H.candidates(3, 512))


def test_golfed_oracle():
    import compile42
    import tm
    g, halts = H.hadamard(3)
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
    rows = open(os.path.join(HERE, '..', 'machines', 'hadamard_native.txt')).read().strip()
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
    if os.path.exists(os.path.join(HERE, '..', 'machines', 'hadamard_native.txt')):
        test_export()
    print('hadamard ok')
