"""Gilbreath machine tests (run: python3 cryptids/test_gilbreath.py).

1. At each check the logical machine's array equals the reference anti-diagonal
   [R_0[j], R_1[j-1], ..., R_j[0]] (first 30 checks, primes up to 127), and the gap between the
   prime generator and the array never closes.
2. Positive control: expecting 2 instead of 1 halts at the very first check (R_1[0] = 1).
3. The exported 2-symbol table runs without halting in the budget.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE, os.path.join(HERE, '..', 'native')]
import gilbreath


def primes(n):
    out, m = [], 2
    while len(out) < n:
        if all(m % d for d in range(2, m)):
            out.append(m)
        m += 1
    return out


def diagonals(n):
    L, res = [], []
    for p in primes(n):
        x, new = p, []
        for v in L:
            new.append(x)
            x = abs(x - v)
        new.append(x)
        L = new
        res.append(list(L))
    return res


def run_logical(nchecks, expect=1, maxsteps=10 ** 9):
    g, halts = gilbreath.gilbreath(expect)
    tape, h, q = {}, 0, g.start
    got = []
    for _ in range(maxsteps):
        s = tape.get(h, 'B')
        if q == 'CK1':
            got.append(gilbreath.array(tape))
            cells = sorted(k for k, v in tape.items() if v != 'B')
            gap = next(b - a - 1 for a, b in zip(cells, cells[1:]) if b - a > 1)
            assert gap >= 2, ('generator meets the array', gap)
            if len(got) >= nchecks:
                return None, got
        tr = g.d.get((q, s))
        if tr is None:
            assert (q, s) in halts, ('undefined transition reached', q, s)
            return (q, s), got
        tape[h], mv, q = tr
        h += 1 if mv == 'R' else -1
    raise AssertionError('step budget')


def test_logical(n=30):
    halted, got = run_logical(n)
    assert halted is None
    assert got == diagonals(n + 1)[1:]


def test_control():
    halted, got = run_logical(3, expect=2)
    assert halted is not None and len(got) == 1 and got[0] == [3, 1], (halted, got)


def test_golfed_control():
    """expect=2 compiled and golfed to 2 symbols still halts (at the first check)."""
    import compile42
    import tm
    g, halts = gilbreath.gilbreath(expect=2)
    T, s, _, _ = compile42.compile_sides(g, halts=halts)
    T2, s2, _ = tm.golf(T, s, budget=100_000)
    r = tm.run(T2, s2, 5_000_000)
    assert r['halted'] is not None and r['how'] == tm.HALT, r


def test_export(steps=5_000_000):
    rows = open(os.path.join(HERE, '..', 'machines', 'gilbreath_native.txt')).read().strip()
    act = lambda x: None if x == '---' else (int(x[0]), x[1], int(x[2:]))
    T = [[act(x) for x in r.split(',')] for r in rows.split('_')]
    tape, h, q = {}, 0, 0
    for i in range(steps):
        a = T[q][tape.get(h, 0)]
        assert a is not None, ('halted at step', i)
        tape[h], mv, q = a
        h += 1 if mv == 'R' else -1


if __name__ == '__main__':
    test_logical()
    test_control()
    test_golfed_control()
    if os.path.exists(os.path.join(HERE, '..', 'machines', 'gilbreath_native.txt')):
        test_export()
    print('gilbreath ok')
