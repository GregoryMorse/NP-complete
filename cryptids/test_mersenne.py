"""Mersenne-prime beeper tests (run: python3 cryptids/test_mersenne.py).

1. The design beeps exactly at the Mersenne primes 3, 7, 31, 127 (the composite candidates 15
   and 63 are skipped), reading m off the tape at each beep.
2. The committed machine files are what `tm.export` writes for the design, and the committed
   table beeps at the same steps.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE, os.path.join(HERE, '..', 'native')]
import mersenne
import tm

MACH = os.path.join(HERE, '..', 'machines', 'mersenne_native')


def test_design():
    assert mersenne.beeps(4) == mersenne.mersenne_primes(4) == [3, 7, 31, 127]


def test_export(steps=2_000_000):
    order, idx, txt, tbl, std = tm.tables(mersenne.T, mersenne.START, mersenne.BEEP)
    assert open(MACH + '.txt').read().strip() == txt
    act = lambda x: None if x == '---' else (int(x[0]), x[1], int(x[2:]))
    T = [[act(x) for x in r.split(',')] for r in txt.split('_')]
    beep = idx[mersenne.BEEP]
    tape, h, q, got = {}, 0, 0, []
    for n in range(steps):
        if q == beep:
            got.append(n)
        tape[h], mv, q = T[q][tape.get(h, 0)]
        h += 1 if mv == 'R' else -1
    want = tm.run(mersenne.T, mersenne.START, steps, beep=mersenne.BEEP)['beeps']
    assert got == want and len(got) == 4, (got, want)


if __name__ == '__main__':
    test_design()
    test_export()
    print('mersenne ok')
