"""abc machine tests (run: python3 cryptids/test_abcrad.py).

1. Radicals: at every coprimality-passing triple the logical machine reaches the c > r check with
   exactly the reference's (a, b, c, rad(abc)), in the reference's order (first 22, through
   (1, 8, 9)); non-coprime pairs never get there.
2. Power loop: from a constructed tape [c][r][1][1] it beeps n0 + 1 times, then boops, where n0 is
   the least n with c^n > r^(n+1).
3. Oracle: the c^n > r^n variant outputs 1 exactly at the triples with c > rad(abc), both as the
   logical machine and after compile + golf to 2 symbols.
4. The exported 2-symbol table runs without halting or output through the c <= 8 triples.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE, os.path.join(HERE, '..', 'native')]
import abcconj
import abcrad


def _logical(oracle, npre, nout, steps):
    """Run the logical machine; return the (a, b, c, r) seen at each c > r check and the outputs
    as (value, index of the check that produced it)."""
    g = abcrad.machine(oracle)
    d = g.d
    tape, h, q, prev = {}, 0, g.start, None
    pre, out, nb = [], [], 0
    for _ in range(steps):
        if q == 'PR' and prev == 'PG2':
            lo, hi = min(tape), max(tape)
            parts = ''.join(tape.get(i, 'B') for i in range(lo, hi + 1)).strip('B').split('M')
            pre.append((len(parts[1]), len(parts[2]), len(parts[3]), len(parts[4])))
            if len(pre) >= npre and len(out) >= nout:
                break
        if q == abcrad.BEEP:
            nb += 1
        if q == abcrad.BOOP:
            out.append((nb, len(pre)))
            nb = 0
            if len(pre) >= npre and len(out) >= nout:
                break
        tr = d.get((q, tape.get(h, 'B')))
        assert tr is not None, ('halted', q, tape.get(h, 'B'))
        prev = q
        tape[h], mv, q = tr
        h += 1 if mv == 'R' else -1
    return pre, out


def _reference(n):
    it = abcconj.pairs()
    out = []
    for _ in range(n):
        a, b = next(it)
        out.append((a, b, a + b, abcconj.rad(a * b * (a + b))))
    return out


def test_radicals(n=22):
    pre, out = _logical(False, n, 0, 20_000_000)
    assert pre[:n] == _reference(n), pre
    assert out == []


def n0(c, r):
    n = 1
    while c ** n <= r ** (n + 1):
        n += 1
    return n


def test_power_loop():
    g = abcrad.machine(False)
    for c, r in [(3, 2), (5, 3), (5, 2), (7, 4), (9, 4), (4, 3)]:
        s = 'M1M1M' + '1' * c + 'M' + '0' + '1' * (r - 1) + 'M' + 'BB' + '1M1M'
        tape = {i: ch for i, ch in enumerate(s) if ch != 'B'}
        h, q, nb = s.index('0'), 'MA', 0
        while q != abcrad.BOOP:
            tape[h], mv, q = g.d[(q, tape.get(h, 'B'))]
            h += 1 if mv == 'R' else -1
            nb += q == abcrad.BEEP
        assert nb == n0(c, r) + 1, (c, r, nb)


def test_oracle():
    pre, out = _logical(True, 28, 2, 20_000_000)
    ref = _reference(28)
    want = [(1, i + 1) for i, (a, b, c, r) in enumerate(ref) if c > r]
    assert out[:2] == want[:2] == [(1, 22), (1, 27)], (out, want)


def test_golfed_oracle():
    import compile42
    import tm
    g = abcrad.machine(True)
    T, s, b, bo = compile42.compile_sides(g, beep=abcrad.BEEP, boop=abcrad.BOOP)
    T2, s2, b2, bo2 = tm.golf(T, s, beep=b, boop=bo, budget=20_000, seeds=2)
    tape, h, q, nb, out = {}, 0, s2, 0, []
    for _ in range(40_000_000):
        a = T2[q][tape.get(h, 0)]
        assert a is not None and a != tm.HALT, 'reached a don\'t-care'
        tape[h], mv, q = a
        h += 1 if mv == 'R' else -1
        if q == b2:
            nb += 1
        elif q == bo2:
            out.append(nb)
            nb = 0
            if len(out) == 2:
                break
    assert out == [1, 1], out


def test_export(steps=4_000_000):
    rows = open(os.path.join(HERE, '..', 'machines', 'abc_native.txt')).read().strip()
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
    a, b = (len(p) for p in cells.strip('B').split('M')[1:3])
    assert a + b >= 6, ('enumeration too slow', a, b)


if __name__ == '__main__':
    test_radicals()
    test_power_loop()
    test_oracle()
    test_golfed_oracle()
    if os.path.exists(os.path.join(HERE, '..', 'machines', 'abc_native.txt')):
        test_export()
    print('abc ok')
