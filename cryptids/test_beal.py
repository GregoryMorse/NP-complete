"""Beal machine tests (run: python3 cryptids/test_beal.py).

1. Every is_power call is decoded: for N = 2, 3, ... the list L holds exactly the powers below N
   (exponent >= 3), and for every power N each P in L is tried, in order, with Q = N - P, as in
   the reference, up to N = 130.
2. The gcd routine alone: started on P' M Q it reaches the "gcd 1" halt iff gcd(P', Q) = 1, for
   all 1 <= P', Q <= 24.
3. Positive control: without the gcd test it halts at 8 + 8 = 16, logically and compiled +
   golfed.
4. The exported 2-symbol machine never halts within its budget.
"""
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE, os.path.join(HERE, '..', 'native')]
import beal as Bm


def run(no_gcd=False, maxn=300, steps=10 ** 10):
    g, halts = Bm.beal(no_gcd)
    tape, h, q, prev, log, ns = {}, 0, g.start, None, [], []
    for _ in range(steps):
        if q == 'AI0' and prev in ('CNg', 'KV'):
            s = ''.join(tape.get(i, 'B') for i in range(min(tape), max(tape) + 1)).strip('B')
            head, _, work = s.partition('MM')
            blocks = head.split('M')
            N, L = len(blocks[0]), [len(b) for b in blocks[1:]]
            if prev == 'CNg':
                assert set(s) <= set('1M') and work == '1' * N + 'M', s
                if N > maxn:
                    return log, ns, None
                assert L == [p for p in range(2, N) if Bm.is_power(p)], (N, L)
                ns.append(N)
            else:
                w, P, Q, end = work.split('M')
                assert set(P + Q + w) == {'1'} and len(w) == N and end == '', s
                assert len(P) + len(Q) == N and len(P) in L, s
                log.append((N, len(P)))
        sym = tape.get(h, 'B')
        tr = g.d.get((q, sym))
        if tr is None:
            assert (q, sym) in halts, (q, sym)
            return log, ns, log[-1]
        prev = q
        tape[h], mv, q = tr
        h += 1 if mv == 'R' else -1
    raise AssertionError('step budget')


def test_logical():
    log, ns, halted = run(maxn=130)
    want, none = Bm.events(130)
    assert ns == list(range(2, 131)) and halted is None and none is None and log == want, \
        (log[-3:], want[len(log) - 1:][:3])


def test_gcd():
    g, halts = Bm.beal()
    for x in range(1, 25):
        for y in range(1, 25):
            cells = '1M' + '1' * x + 'M' + '1' * y
            tape = dict(enumerate(cells))
            h, q = len(cells) - 1, 'G2'
            for _ in range(100_000):
                sym = tape.get(h, 'B')
                tr = g.d.get((q, sym))
                if tr is None:
                    assert (q, sym) in halts and math.gcd(x, y) == 1, (x, y, q, sym)
                    break
                if q == 'EW5':
                    assert math.gcd(x, y) > 1, (x, y)
                    break
                tape[h], mv, q = tr
                h += 1 if mv == 'R' else -1
            else:
                raise AssertionError((x, y))


def test_oracle():
    log, _, halted = run(no_gcd=True)
    want, first = Bm.events(300, no_gcd=True)
    assert first == (16, 8) and halted == (16, 8) and log == want, (halted, log)


def test_golfed_oracle():
    import compile42
    import tm
    g, halts = Bm.beal(no_gcd=True)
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
    rows = open(os.path.join(HERE, '..', 'machines', 'beal_native.txt')).read().strip()
    act = lambda x: None if x == '---' else (int(x[0]), x[1], int(x[2:]))
    T = [[act(x) for x in r.split(',')] for r in rows.split('_')]
    tape, h, q = {}, 0, 0
    for _ in range(steps):
        a = T[q][tape.get(h, 0)]
        assert a is not None, 'halted'
        tape[h], mv, q = a
        h += 1 if mv == 'R' else -1


if __name__ == '__main__':
    test_gcd()
    test_oracle()
    test_logical()
    test_golfed_oracle()
    if os.path.exists(os.path.join(HERE, '..', 'machines', 'beal_native.txt')):
        test_export()
    print('beal ok')
