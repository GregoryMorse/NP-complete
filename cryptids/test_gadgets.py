"""Tests for cryptids/gadgets.py (run: python3 cryptids/test_gadgets.py)."""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'native'))
import gadgets


def _run(m, tape, finals, maxs=400000):
    q, h = m.start, 0
    for _ in range(maxs):
        if q in finals:
            return q, tape, h
        tr = m.d.get((q, tape.get(h, 'B')))
        if tr is None:
            return ('HALT', q), tape, h
        tape[h], mv, q = tr
        h += 1 if mv == 'R' else -1
    return ('TIMEOUT', q), tape, h


def _build(s):
    return {i: c for i, c in enumerate(s) if c != 'B'}


def test_copy():
    m = gadgets.copy_block()
    for n in range(0, 9):
        q, tp, h = _run(m, _build('M' + '1' * n + 'M'), {'done'})
        got = ''.join(tp.get(i, 'B') for i in range(0, max(tp) + 1))
        assert q == 'done' and got == 'M' + '1' * n + 'M' + '1' * n + 'M', (n, q, got)


def test_mod():
    m = gadgets.mod_block()
    for mm in range(1, 20):
        for d in range(1, 13):
            q, tp, h = _run(m, _build('M' + '1' * mm + 'M' + '1' * d + 'M'), {'DIV', 'NDIV'})
            assert (q == 'DIV') == (mm % d == 0), (mm, d, q)
            assert ''.join(tp.get(i, 'B') for i in range(0, max(tp) + 1)) == \
                'M' + '1' * mm + 'M' + '1' * d + 'M', (mm, d, 'restore')


if __name__ == '__main__':
    test_copy()
    test_mod()
    print('cryptids gadgets ok')
