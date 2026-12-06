"""Infinitely many Mersenne primes (BBB): a 2-symbol machine, hand-designed like the twin-prime
beeper (`twin/design.py`), that beeps once for each Mersenne prime 2^n - 1, in increasing order,
so it beeps infinitely often iff there are infinitely many Mersenne primes.

Tape (blank elsewhere):   D 0 R      exactly as in the twin machine:
  D : d cells, all 1 except one hole (0), a counter mod d
  0 : the separator
  R : r = m - d cells
Candidates m = 3, 7, 15, 31, ... = 2^n - 1; divisors d = 2 .. m - 1.

Differences from the twin machine:
  * check: D's hole after the walk is at (m - 1) mod d, so d | m iff it is on D's last cell (X1);
    otherwise H0 fills it and d passes (no m + 2 test);
  * rebuild: on a failure the hole and the separator are filled, giving one block of m + 1 ones,
    which is doubled (D1..D6: erase the leftmost one, append two at the right end, beyond a
    separator) to 2m + 2 ones; D4 (on 1), C5, G1 then cut D = 1 0 and the separator: candidate
    2m + 1.
  * start: C5 on the blank tape (its 0-transition, used only there) and C1 write 1 1, whose
    doubling gives 1 1 1 1, i.e. m = 3, d = 2.
"""
T = {
    'C5': ((1, 'R', 'C1'), (0, 'R', 'G1')),   # start state (0: start only); 1: D's hole
    'C1': ((1, 'L', 'D6'), (1, 'R', 'C1')),   # fill the separator, then double
    # --- doubling: 1^k -> 0 1^2k ---------------------------------------------
    'D1': ((0, 'R', 'D4'), (0, 'R', 'D2')),   # erase the leftmost one; 0: left part empty
    'D2': ((0, 'R', 'D3'), (1, 'R', 'D2')),   # right past the left part
    'D3': ((1, 'R', 'D4'), (1, 'R', 'D3')),   # right past the right part, append ...
    'D4': ((1, 'L', 'D5'), (1, 'R', 'C5')),   # ... two ones; 1: done, at D's first cell
    'D5': ((0, 'L', 'D6'), (1, 'L', 'D5')),   # back past the right part
    'D6': ((0, 'R', 'D1'), (1, 'L', 'D6')),   # back to the left end
    # --- shift: d += 1, r -= 1 -----------------------------------------------
    'G1': (None,           (0, 'R', 'G2')),   # R's cell 0 becomes the separator
    'G2': ((0, 'L', 'BP'), (0, 'L', 'Y1')),   # R empty: every d passed -> beep; else first R hole
    'BP': ((0, 'L', 'X1'), None),             # BEEP state (only entered from G2 on 0)
    # --- walk (as in the twin machine) ---------------------------------------
    'B':  ((0, 'L', 'V'),  (0, 'L', 'Y1')),
    'Y1': ((0, 'L', 'Y2'), (1, 'L', 'Y1')),
    'Y2': ((1, 'R', 'A'),  (1, 'L', 'Y2')),
    'A':  ((0, 'L', 'W'),  (0, 'R', 'Z1')),
    'W':  ((0, 'R', 'A'),  (1, 'L', 'W')),
    'Z1': ((0, 'R', 'Z2'), (1, 'R', 'Z1')),
    'Z2': ((1, 'R', 'B'),  (1, 'R', 'Z2')),
    # --- check: d | m iff D's hole is on its last cell -----------------------
    'V':  ((0, 'L', 'X1'), (1, 'L', 'V')),    # back to the separator
    'X1': ((1, 'R', 'C1'), (1, 'L', 'H0')),   # hole on d-1: d | m -> fail (rebuild)
    'H0': ((1, 'R', 'H1'), (1, 'L', 'H0')),   # fill the hole -> pass
    'H1': ((0, 'R', 'G1'), (1, 'R', 'H1')),   # to the separator: D's new last cell (the hole)
}
START, BEEP = 'C5', 'BP'


def mersenne_primes(k):
    P = lambda n: n > 1 and all(n % d for d in range(2, int(n ** .5) + 1))
    out, m = [], 3
    while len(out) < k:
        if P(m):
            out.append(m)
        m = 2 * m + 1
    return out


def beeps(k, steps=10 ** 9):
    """The candidate m at each of the first k beeps (m - 1 ones remain on the tape then)."""
    tape, h, q, out = {}, 0, START, []
    for _ in range(steps):
        if q == BEEP:
            out.append(sum(tape.values()) + 1)
            if len(out) >= k:
                break
        w, mv, q = T[q][tape.get(h, 0)]
        tape[h] = w
        h += 1 if mv == 'R' else -1
    return out
