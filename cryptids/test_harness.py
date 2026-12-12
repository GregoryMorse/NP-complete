"""Harness self-test (run: python3 cryptids/test_harness.py).

Validates cryptids/tm.py against the committed twin-prime machine: the shared exporter must
reproduce machines/twinprime_native.* exactly, and the golfer (exact minimisation with the
specified-halt sink) must return the known-minimal 19 states and still beep at the twin primes.
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'twin'))
import tm


def test_twin_roundtrip():
    from design import T, START, BEEP
    _, _, txt, _, std = tm.tables(T, START, beep=BEEP)
    j = json.load(open(os.path.join(HERE, '..', 'machines', 'twinprime_native.json')))
    assert txt == open(os.path.join(HERE, '..', 'machines', 'twinprime_native.txt')).read().strip()
    assert std == j['standard_text']
    assert tm.run(T, START, 2_000_000, beep=BEEP)['beeps']  # beeps at least once


def test_twin_golf_minimal():
    from design import T, START, BEEP
    T2, s2, b2 = tm.golf(T, START, beep=BEEP)
    assert len(T2) == 19, len(T2)                     # twin is already minimal
    r = tm.run(T2, s2, 2_000_000, beep=b2)
    assert r['halted'] is None and len(r['beeps']) == len(tm.run(T, START, 2_000_000, beep=BEEP)['beeps'])


if __name__ == '__main__':
    test_twin_roundtrip()
    test_twin_golf_minimal()
    print('cryptids harness ok')
