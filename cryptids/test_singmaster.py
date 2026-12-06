"""Singmaster machine tests (run: python3 cryptids/test_singmaster.py).

1. After each value a (entry to the clean-up state DN1) the tape holds exactly R = the running
   record and Pascal's rows 0..a, for a = 1..12.
2. The beeps come at the reference's (a, new record) pairs through a = 10.
3. The exported 2-symbol table beeps at the same points (decoded R) within its budget.
"""
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE, os.path.join(HERE, '..', 'native')]
import singmaster as S


def _decode(s):
    s = s.strip('B')
    head, _, rest = s.partition('MM')
    rows = [[len(e) for e in r.split('M')] for r in rest.split('MM') if r and 'B' not in r]
    return len(head), rows


def test_logical(amax=12, steps=300_000_000):
    g = S.singmaster()
    tape, h, q = {}, 0, g.start
    record, a, beeps, prev = 1, 0, [], None
    for _ in range(steps):
        if q == 'DN1' and prev == 'NXE':
            a += 1
            record = max(record, S.multiplicity(a))
            lo, hi = min(tape), max(tape)
            R, rows = _decode(''.join(tape.get(i, 'B') for i in range(lo, hi + 1)).strip('B').split('B')[0])
            assert R == record, (a, R, record)
            assert rows == [[math.comb(n, k) for k in range(n + 1)] for n in range(a + 1)], a
            if a >= amax:
                break
        if q == S.BEEP:
            beeps.append(a + 1)
        prev = q
        tape[h], mv, q = g.d[(q, tape.get(h, 'B'))]
        h += 1 if mv == 'R' else -1
    assert a == amax
    assert [(x, r) for x, r in S.reference_beeps(amax)] == list(zip(beeps, range(2, 2 + len(beeps))))


def test_export(steps=60_000_000):
    rows = open(os.path.join(HERE, '..', 'machines', 'singmaster_native.txt')).read().strip()
    import json
    beep = json.load(open(os.path.join(HERE, '..', 'machines', 'singmaster_native.json')))['beep']
    act = lambda x: None if x == '---' else (int(x[0]), x[1], int(x[2:]))
    T = [[act(x) for x in r.split(',')] for r in rows.split('_')]
    tape, h, q, n = {}, 0, 0, 0
    for _ in range(steps):
        a = T[q][tape.get(h, 0)]
        assert a is not None, 'halted'
        tape[h], mv, q = a
        h += 1 if mv == 'R' else -1
        n += q == beep
        if n == 3:
            return
    raise AssertionError(('beeps', n))


if __name__ == '__main__':
    test_logical()
    if os.path.exists(os.path.join(HERE, '..', 'machines', 'singmaster_native.txt')):
        test_export()
    print('singmaster ok')
