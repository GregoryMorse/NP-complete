"""Erdős–Moser machine tests (run: python3 cryptids/test_erdosmoser.py).

1. At every comparison the tape holds exactly the pairs (i, i^k), i = 1..m, and the (m, k)
   sequence and outcomes match the reference for m = 1..7.
2. Positive control: comparing each new m at k = 1 too halts at 1 + 2 = 3, both logically and
   compiled + golfed.
3. The exported 2-symbol machine never halts within its budget.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE, os.path.join(HERE, '..', 'native')]
import erdosmoser as E


def _pairs(tape):
    s = ''.join(tape.get(i, 'B') for i in range(min(tape), max(tape) + 1)).strip('B')
    assert 'B' not in s and '0' not in s and s.endswith('MM'), s
    b = [len(x) for x in s[:-2].split('M')]
    return list(zip(b[0::2], b[1::2]))


def run(k1=False, maxm=7, steps=10 ** 9):
    g, halts = E.erdosmoser(k1)
    tape, h, q, prev, log = {}, 0, g.start, None, []
    for _ in range(steps):
        if q == 'C0' and prev in ('ME1', 'RN1'):
            pr = _pairs(tape)
            m = len(pr)
            k = next(k for k in range(1 if k1 else 2, 99) if all(p == b ** k for b, p in pr))
            assert [b for b, _ in pr] == list(range(1, m + 1))
            if m > maxm:
                return None, log
            log.append((m, k, sum(p for _, p in pr[:-1]), pr[-1][1]))
        s = tape.get(h, 'B')
        tr = g.d.get((q, s))
        if tr is None:
            assert (q, s) in halts, (q, s)
            return log[-1], log
        prev = q
        tape[h], mv, q = tr
        h += 1 if mv == 'R' else -1
    raise AssertionError('step budget')


def test_logical():
    halted, log = run()
    assert halted is None and log == E.lists(7), log


def test_oracle():
    halted, log = run(k1=True)
    assert halted == (3, 1, 3, 3), halted


def test_golfed_oracle():
    """The oracle variant, compiled to 2 symbols and golfed, reaches its specified halt."""
    import compile42
    import tm
    g, halts = E.erdosmoser(k1=True)
    T, s, _, _ = compile42.compile_sides(g, halts=halts)
    T2, s2, _ = tm.golf(T, s, budget=20_000, seeds=2)
    tape, h, q = {}, 0, s2
    for _ in range(1_000_000):
        a = T2[q][tape.get(h, 0)]
        assert a is not None, 'reached a don\'t-care'
        if a == tm.HALT:
            return
        tape[h], mv, q = a
        h += 1 if mv == 'R' else -1
    raise AssertionError('no halt')


def test_export(steps=20_000_000):
    rows = open(os.path.join(HERE, '..', 'machines', 'erdosmoser_native.txt')).read().strip()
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
    if os.path.exists(os.path.join(HERE, '..', 'machines', 'erdosmoser_native.txt')):
        test_export()
    print('erdosmoser ok')
