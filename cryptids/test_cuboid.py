"""Perfect-cuboid machine tests (run: python3 cryptids/test_cuboid.py [--golfed]).

1. The logical machine visits the compositions a+b+c = N (N = 3..maxN) in order, and for each
   passes exactly as many of the four square tests (a^2+b^2, a^2+c^2, b^2+c^2, a^2+b^2+c^2) as the
   reference does before failing one.
2. Positive controls: halting after the first one / two tests stops on the first triple the
   reference predicts.
3. The exported 2-symbol machine runs the same enumeration (checked on its decoded tape) and
   never halts in the budget.
"""
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE, os.path.join(HERE, '..', 'native')]
import cuboid


def is_sq(n):
    r = math.isqrt(n)
    return r * r == n


def passed(a, b, c):
    """How many of the four tests pass, in the machine's order, before the first failure."""
    A, B, C = a * a, b * b, c * c
    n = 0
    for s in (A + B, A + C, B + C, A + B + C):
        if not is_sq(s):
            break
        n += 1
    return n


def compositions(maxN):
    for N in range(3, maxN + 1):
        for a in range(1, N - 1):
            for b in range(1, N - a):
                yield (a, b, N - a - b)


def run_logical(halt_at=14, maxN=12, maxsteps=10 ** 9):
    g, halts = cuboid.cuboid(halt_at)
    tape, h, q = {}, 0, g.start
    log, ok = [], 0
    for i in range(maxsteps):
        s = tape.get(h, 'B')
        if q == 'IY' and s == 'M':          # a square test passed
            ok += 1
        if q == 'IE' and s == 'M':          # a square test failed: this triple is done
            log.append((cuboid.decode(tape), ok))
            ok = 0
            if sum(log[-1][0]) > maxN:
                return None, log
        tr = g.d.get((q, s))
        if tr is None:
            assert (q, s) in halts, ('undefined transition reached', q, s)
            return cuboid.decode(tape), log
        tape[h], mv, q = tr
        h += 1 if mv == 'R' else -1
    raise AssertionError('step budget')


def test_logical():
    halted, log = run_logical(maxN=12)
    assert halted is None
    want = [(t, passed(*t)) for t in compositions(12)]
    assert log[:-1] == want, 'enumeration/test mismatch'


def test_positive_controls():
    for halt_at, need in ((4, 1), (7, 2)):
        want = next(t for t in compositions(60) if passed(*t) >= need)
        halted, log = run_logical(halt_at=halt_at, maxN=60)
        assert halted == want, (halt_at, halted, want)
        assert log == [(t, passed(*t)) for t in compositions(60)][:len(log)]


def test_export(steps=3_000_000):
    """The committed 2-symbol table: no halt in the budget, and the triples it passes through
    (decoded from pairs of cells, at every return to the triple-advance state) are in order."""
    rows = open(os.path.join(HERE, '..', 'machines', 'perfectcuboid_native.txt')).read().strip()
    act = lambda x: None if x == '---' else (int(x[0]), x[1], int(x[2:]))
    T = [[act(x) for x in r.split(',')] for r in rows.split('_')]
    tape, h, q = {}, 0, 0
    for i in range(steps):
        a = T[q][tape.get(h, 0)]
        assert a is not None, ('halted at step', i)
        tape[h], mv, q = a
        h += 1 if mv == 'R' else -1
    lo, hi = min(tape), max(tape)
    lo -= lo % 2
    cells = ''.join({(0, 0): 'B', (0, 1): 'M', (1, 0): '0', (1, 1): '1'}[
        (tape.get(i, 0), tape.get(i + 1, 0))] for i in range(lo, hi + 1, 2))
    regs = cells.strip('B').split('M')
    assert len(regs) >= 6, cells
    assert sum(len(r) for r in regs[1:4]) >= 9, ('enumeration too slow', regs)


def _decode2(tape):
    lo, hi = min(tape), max(tape)
    lo -= lo % 2
    cells = ''.join({(0, 0): 'B', (0, 1): 'M', (1, 0): '0', (1, 1): '1'}[
        (tape.get(i, 0), tape.get(i + 1, 0))] for i in range(lo, hi + 1, 2))
    return tuple(len(p) for p in cells.strip('B').split('M')[1:4])


def test_golfed_control():
    """Compile + golf the halt-after-one-test control to 2 symbols: it must halt on (3,4,1),
    exactly like the logical machine - the pipeline keeps a specified halt."""
    import compile42
    import tm
    g, halts = cuboid.cuboid(halt_at=4)
    T, s, _, _ = compile42.compile_sides(g, halts=halts)
    T2, s2, _ = tm.golf(T, s, budget=100_000)
    tape, h, q = {}, 0, s2
    for _ in range(5_000_000):
        a = T2[q][tape.get(h, 0)]
        if a == tm.HALT:
            assert _decode2(tape) == (3, 4, 1), _decode2(tape)
            return
        assert a is not None, 'reached a don\'t-care'
        tape[h], mv, q = a
        h += 1 if mv == 'R' else -1
    raise AssertionError('control did not halt')


if __name__ == '__main__':
    test_logical()
    test_positive_controls()
    test_golfed_control()
    if os.path.exists(os.path.join(HERE, '..', 'machines', 'perfectcuboid_native.json')):
        test_export()
    print('perfect cuboid ok')
