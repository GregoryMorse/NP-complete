"""Erdős–Straus machine tests (run: python3 cryptids/test_erdosstraus.py).

1. At every divisibility test the tape holds exactly R = D, A = a, S = n^2, N = n, Bb = b,
   Q = by, and the tests come in the reference's order, for n = 2..14 (x < n at n = 7, 13).
2. Positive control: trying x = n only, it halts at n = 7 (3/7 is not 1/y + 1/z), logically
   and compiled + golfed.
3. The exported 2-symbol machine never halts within its budget.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE, os.path.join(HERE, '..', 'native')]
import erdosstraus as E


def run(only_x_n=False, maxn=14, steps=10 ** 10):
    g, halts = E.erdosstraus(only_x_n)
    tape, h, q, prev, log = {}, 0, g.start, None, []
    for _ in range(steps):
        if q == 'T1' and prev == 'C6':
            s = ''.join(tape.get(i, 'B') for i in range(min(tape), max(tape) + 1)).strip('B')
            assert set(s) <= set('1M'), s
            D, A, S, N, Bb, Q = map(len, s.split('M'))
            assert S == N * N, (S, N)
            if N > maxn:
                return log, None
            log.append((N, A, Bb, D, Q))
        s = tape.get(h, 'B')
        tr = g.d.get((q, s))
        if tr is None:
            assert (q, s) in halts, (q, s)
            return log, log[-1][0] if log else None
        prev = q
        tape[h], mv, q = tr
        h += 1 if mv == 'R' else -1
    raise AssertionError('step budget')


def test_logical():
    log, halted = run(maxn=14)
    want, none = E.tests(14)
    assert none is None and halted is None and log == want, (log[-3:], want[len(log) - 1:][:3])


def test_oracle():
    log, halted = run(only_x_n=True)
    want, n = E.tests(12, only_x_n=True)
    assert n == 7 and halted == 7 and log == want, (halted, log[-3:])


def test_golfed_oracle():
    import compile42
    import tm
    g, halts = E.erdosstraus(only_x_n=True)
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
    rows = open(os.path.join(HERE, '..', 'machines', 'erdosstraus_native.txt')).read().strip()
    act = lambda x: None if x == '---' else (int(x[0]), x[1], int(x[2:]))
    T = [[act(x) for x in r.split(',')] for r in rows.split('_')]
    tape, h, q = {}, 0, 0
    for _ in range(steps):
        a = T[q][tape.get(h, 0)]
        assert a is not None, 'halted'
        tape[h], mv, q = a
        h += 1 if mv == 'R' else -1


if __name__ == '__main__':
    test_logical()
    test_oracle()
    test_golfed_oracle()
    if os.path.exists(os.path.join(HERE, '..', 'machines', 'erdosstraus_native.txt')):
        test_export()
    print('erdosstraus ok')
