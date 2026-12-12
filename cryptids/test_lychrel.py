"""196 / Lychrel machine tests (run: python3 cryptids/test_lychrel.py).

1. At the start of every compare pass the tape holds S = x and P = rev(x) (digits, LSD first)
   for x = 196, 887, 1675, ... (10 rounds), and the machine does not halt.
2. Positive controls: started at 87 it halts at 4884 (4 rounds), at 89 at 8813200023188 (24
   rounds), at a palindrome after its first (copying) round; compiled + golfed, the 87 machine
   halts too.
3. The exported 2-symbol machine never halts within its budget.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE, os.path.join(HERE, '..', 'native')]
import lychrel as L


def run(start, rounds, steps=10 ** 9):
    """The numbers x seen at compare passes (at most rounds + 1), and whether it halted."""
    g, halts = L.lychrel(start)
    tape, h, q, prev, seen = {}, 0, g.start, None, []
    for _ in range(steps):
        if q == 'CQ' and prev in ('SW2',):
            P, S = L.decode(tape)
            assert P == S[::-1], (P, S)
            seen.append(int(''.join(map(str, S[::-1]))))
            if len(seen) > rounds:
                return seen, False
        s = tape.get(h, 'B')
        tr = g.d.get((q, s))
        if tr is None:
            assert (q, s) in halts, (q, s)
            return seen, True
        prev = q
        tape[h], mv, q = tr
        h += 1 if mv == 'R' else -1
    raise AssertionError('step budget')


def test_196():
    seen, halted = run(196, 10)
    assert not halted and seen == L.trajectory(196, 10), seen


def test_controls():
    for start, n in ((87, 4), (89, 24), (5, 0), (1221, 0), (10, 1), (19, 2)):
        seen, halted = run(start, n + 1)
        want = L.trajectory(start, n)
        assert halted and seen == want and str(want[-1]) == str(want[-1])[::-1], (start, seen)


def test_golfed_oracle():
    import compile42
    import tm
    g, halts = L.lychrel(87)
    T, s, _, _ = compile42.compile_sides(g, halts=halts)
    T2, s2, _ = tm.golf(T, s, budget=20_000, seeds=2)
    tape, h, q = {}, 0, s2
    for _ in range(5_000_000):
        a = T2[q][tape.get(h, 0)]
        assert a is not None, 'reached a don\'t-care'
        if a == tm.HALT:
            return
        tape[h], mv, q = a
        h += 1 if mv == 'R' else -1
    raise AssertionError('no halt')


def test_export(steps=20_000_000):
    rows = open(os.path.join(HERE, '..', 'machines', 'lychrel196_native.txt')).read().strip()
    act = lambda x: None if x == '---' else (int(x[0]), x[1], int(x[2:]))
    T = [[act(x) for x in r.split(',')] for r in rows.split('_')]
    tape, h, q = {}, 0, 0
    for _ in range(steps):
        a = T[q][tape.get(h, 0)]
        assert a is not None, 'halted'
        tape[h], mv, q = a
        h += 1 if mv == 'R' else -1


if __name__ == '__main__':
    test_196()
    test_controls()
    test_golfed_oracle()
    if os.path.exists(os.path.join(HERE, '..', 'machines', 'lychrel196_native.txt')):
        test_export()
    print('lychrel ok')
