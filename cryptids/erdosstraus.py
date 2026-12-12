"""Erdős–Straus (BB): a 4-symbol logical machine that halts iff some n >= 2 has no x, y, z >= 1
with 4/n = 1/x + 1/y + 1/z (the conjecture: every n has one).

With a = 4x - n and b = nx the equation reads 1/y + 1/z = a/b, so z = by / D with D = ay - b,
and y <= z means D <= b.  For n = 2, 3, ... the machine tries x = n, n-1, ... while a >= 1 and,
for each x, y = 1, 2, ... until D > b; D > 0 and D | by is a solution (next n).  If a drops
below 1 first, n is a counterexample: HALT.

Tape (blank elsewhere):

    R M A M S M N M Bb M Q          A = a, S = n^2, N = n, Bb = b, Q = by (all unary 1's)

R is the signed value D = ay - b at the left end: -D zeros if negative, D ones if positive.
Each y-step adds a to it unit by unit (a zero at the end is erased, else a one is prepended)
and appends b to Q.  The checks pair units across the tape:

  D vs b    (D > 0 only) a unit of D against a unit of Bb until one side runs out;
  D | Q     each unit of Q advances a mark through D, reset whenever it completes; divisible
            iff D is unmarked when Q runs out;
  next x    R and Q erased, a -= 4 (four units off A's left end; HALT if A runs out), b -= n,
            then R := -b;
  next n    everything but S and N erased, S += 2n + 1, n += 1, A := 3n, Bb := S, R := -b.
"""
import logic


def erdosstraus(only_x_n=False):
    """only_x_n=True (a test oracle) tries x = n only: it halts at the first n where that fails."""
    g = logic.LTM('I0')
    t = g.t
    t('I0', 'B', 'M', 'L', 'I1')                  # S = N = 1, then the n-step makes n = 2
    t('I1', 'B', '1', 'L', 'I2')
    t('I2', 'B', 'M', 'L', 'I3')
    t('I3', 'B', '1', 'R', 'G1')
    # ---- n-step: erase all but S and N ------------------------------------------------------
    t('NS', '01M', '.', 'R', 'NS')
    t('NS', 'B', '.', 'L', 'E1')
    t('E1', '01', 'B', 'L', 'E1')                 # Q
    t('E1', 'M', 'B', 'L', 'E2')
    t('E2', '01', 'B', 'L', 'E2')                 # Bb
    t('E2', 'M', '.', 'L', 'E3')
    t('E3', '1', '.', 'L', 'E3')
    t('E3', 'M', '.', 'L', 'E4')
    t('E4', '1', '.', 'L', 'E4')
    t('E4', 'M', 'B', 'L', 'E5')
    t('E5', '01M', 'B', 'L', 'E5')                # A and R
    t('E5', 'B', '.', 'R', 'E6')
    t('E6', 'B', '.', 'R', 'E6')
    t('E6', '1', '.', 'R', 'G1')
    # S += 2n (two units prepended per unit of N), then + 1; n += 1
    t('G1', '1', '.', 'R', 'G1')
    t('G1', 'M', '.', 'R', 'G2')
    t('G2', '0', '.', 'R', 'G2')
    t('G2', '1', '0', 'L', 'G3')
    t('G2', 'M', '.', 'L', 'G5')
    t('G3', '01M', '.', 'L', 'G3')
    t('G3', 'B', '1', 'L', 'G4')
    t('G4', 'B', '1', 'R', 'G1')
    t('G5', '0', '1', 'L', 'G5')
    t('G5', 'M', '.', 'L', 'G6')
    t('G6', '1', '.', 'L', 'G6')
    t('G6', 'B', '1', 'R', 'G7')
    t('G7', '1', '.', 'R', 'G7')
    t('G7', 'M', '.', 'R', 'G8')
    t('G8', '1', '.', 'R', 'G8')
    t('G8', 'M', '1', 'R', 'G9')
    t('G9', 'B', 'M', 'L', 'H0')
    # A := 3n (three units prepended per unit of N)
    t('H0', '01M', '.', 'L', 'H0')
    t('H0', 'B', 'M', 'R', 'H2')
    t('H1', '1', '.', 'R', 'H1')
    t('H1', 'M', '.', 'R', 'H2')
    t('H2', '1', '.', 'R', 'H2')
    t('H2', 'M', '.', 'R', 'H3')
    t('H3', '0', '.', 'R', 'H3')
    t('H3', '1', '0', 'L', 'H4')
    t('H3', 'M', '.', 'L', 'H7')
    t('H4', '01M', '.', 'L', 'H4')
    t('H4', 'B', '1', 'L', 'H5')
    t('H5', 'B', '1', 'L', 'H6')
    t('H6', 'B', '1', 'R', 'H1')
    t('H7', '0', '1', 'L', 'H7')
    t('H7', 'M', '.', 'L', 'H8')
    t('H8', '1M', '.', 'L', 'H8')
    t('H8', 'B', 'M', 'R', 'J1')                  # R | A boundary
    # Bb := S
    t('J0', 'M', '.', 'R', 'J1')
    t('J1', '1', '.', 'R', 'J1')
    t('J1', 'M', '.', 'R', 'J3')
    t('J3', '0', '.', 'R', 'J3')
    t('J3', '1', '0', 'R', 'J4')
    t('J3', 'M', '.', 'L', 'J6')
    t('J4', '01M', '.', 'R', 'J4')
    t('J4', 'B', '1', 'L', 'J5')
    t('J5', '01M', '.', 'L', 'J5')
    t('J5', 'B', '.', 'R', 'J0')
    t('J6', '0', '1', 'L', 'J6')
    t('J6', 'M', '.', 'R', 'J7')
    t('J7', '01M', '.', 'R', 'J7')
    t('J7', 'B', 'M', 'L', 'K2')
    # ---- x body: R := -b (a zero prepended per unit of Bb) -----------------------------------
    t('K1', 'M', '.', 'L', 'K2')
    t('K2', '0', '.', 'L', 'K2')
    t('K2', '1', '0', 'L', 'K3')
    t('K2', 'M', '.', 'R', 'K5')
    t('K3', '01M', '.', 'L', 'K3')
    t('K3', 'B', '0', 'R', 'K4')
    t('K4', '01M', '.', 'R', 'K4')
    t('K4', 'B', '.', 'L', 'K1')
    t('K5', '0', '1', 'R', 'K5')
    t('K5', 'M', '.', 'L', 'Y0')
    # ---- y-step: R += a, Q += b ---------------------------------------------------------------
    t('Y0', '01M', '.', 'L', 'Y0')
    t('Y0', 'B', '.', 'R', 'Y1')
    t('Y1', '01', '.', 'R', 'Y1')
    t('Y1', 'M', '.', 'R', 'Y2')
    t('Y2', '0', '.', 'R', 'Y2')
    t('Y2', '1', '0', 'L', 'Y3')
    t('Y2', 'M', '.', 'L', 'Y6')
    t('Y3', '01M', '.', 'L', 'Y3')
    t('Y3', 'B', '.', 'R', 'Y4')
    t('Y4', '0', 'B', 'R', 'Y1')                  # a negative unit cancels ...
    t('Y4', '1M', '.', 'L', 'Y5')
    t('Y5', 'B', '1', 'R', 'Y1')                  # ... else a positive one is added
    t('Y6', '0', '1', 'L', 'Y6')
    t('Y6', 'M', '.', 'R', 'Z0')
    t('Z0', '01M', '.', 'R', 'Z0')
    t('Z0', 'B', '.', 'L', 'Z1')
    t('Z1', '1', '.', 'L', 'Z1')
    t('Z1', 'M', '.', 'L', 'Z2')
    t('Z2', '0', '.', 'L', 'Z2')
    t('Z2', '1', '0', 'R', 'Z3')
    t('Z2', 'M', '.', 'R', 'Z4')
    t('Z3', '01M', '.', 'R', 'Z3')
    t('Z3', 'B', '1', 'L', 'Z1')
    t('Z4', '0', '1', 'R', 'Z4')
    t('Z4', 'M', '.', 'L', 'W0')
    t('W0', '01M', '.', 'L', 'W0')
    t('W0', 'B', '.', 'R', 'W1')
    t('W1', '0', '.', 'R', 'Y1')                  # D <= 0: next y
    t('W1', 'M', '.', 'R', 'Y2')
    t('W1', '1', '0', 'R', 'C2')                  # D > 0: compare with b
    # ---- D vs b ------------------------------------------------------------------------------
    t('C0', '01M', '.', 'L', 'C0')
    t('C0', 'B', '.', 'R', 'C1')
    t('C1', '0', '.', 'R', 'C1')
    t('C1', '1', '0', 'R', 'C2')
    t('C1', 'M', '.', 'L', 'C5')                  # D <= b: test
    t('C2', '01M', '.', 'R', 'C2')
    t('C2', 'B', '.', 'L', 'C3')
    t('C3', '1', '.', 'L', 'C3')
    t('C3', 'M', '.', 'L', 'C4')
    t('C4', '0', '.', 'L', 'C4')
    t('C4', '1', '0', 'L', 'C0')
    t('C4', 'M', '.', 'R', 'XR')                  # D > b: next x
    t('C5', '01M', '.', 'L', 'C5')
    t('C5', 'B', '.', 'R', 'C6')
    t('C6', '0', '1', 'R', 'C6')
    t('C6', '1M', '.', 'R', 'C6')
    t('C6', 'B', '.', 'L', 'T1')
    # ---- D | Q -------------------------------------------------------------------------------
    t('T1', '1', '.', 'L', 'T1')
    t('T1', '0M', '.', 'R', 'T2')
    t('T2', '1', '0', 'L', 'T3')
    t('T2', 'B', '.', 'L', 'TE')                  # Q used up
    t('T3', '01M', '.', 'L', 'T3')
    t('T3', 'B', '.', 'R', 'T4')
    t('T4', '0', '.', 'R', 'T4')
    t('T4', '1', '0', 'R', 'T5')
    t('T5', '1', '.', 'R', 'T6')
    t('T5', 'M', '.', 'L', 'T7')                  # D's last unit: reset the mark
    t('T6', '01M', '.', 'R', 'T6')
    t('T6', 'B', '.', 'L', 'T1')
    t('T7', '0', '1', 'L', 'T7')
    t('T7', 'B', '.', 'R', 'T6')
    t('TE', '01M', '.', 'L', 'TE')
    t('TE', 'B', '.', 'R', 'TE2')
    t('TE2', '1', '.', 'R', 'NS')                 # D | by: a solution, next n
    t('TE2', '0', '1', 'R', 'TR')
    t('TR', '0', '1', 'R', 'TR')
    t('TR', '1M', '.', 'R', 'TR')
    t('TR', 'B', '.', 'L', 'Y0')
    # ---- next x ------------------------------------------------------------------------------
    t('XR', '0', '1', 'R', 'XR')
    t('XR', 'M', '.', 'R', 'XQ')
    t('XQ', '01', 'B', 'R', 'XQ')
    t('XQ', 'B', '.', 'L', 'XQ2')
    t('XQ2', 'B', '.', 'L', 'XQ2')
    t('XQ2', 'M', '.', 'L', 'XL')
    t('XL', '01M', '.', 'L', 'XL')
    t('XL', 'B', '.', 'R', 'XE')
    t('XE', '01', 'B', 'R', 'XE')
    halts = set()
    if only_x_n:
        halts.add(('XE', 'M'))
    else:
        t('XE', 'M', 'B', 'R', 'XA1')
        t('XA1', '1', 'B', 'R', 'XA2')             # a -= 4 ...
        t('XA2', '1', 'B', 'R', 'XA3')
        t('XA3', '1', 'B', 'R', 'XA4')
        t('XA4', '1', 'M', 'R', 'XA5')
        t('XA5', '1', '.', 'R', 'XW')              # ... and a >= 1 still
        halts |= {('XA2', 'M'), ('XA3', 'M'), ('XA4', 'M'), ('XA5', 'M')}
    t('XW', '01M', '.', 'R', 'XW')                 # b -= n
    t('XW', 'B', '.', 'L', 'XN1')
    t('XN1', 'M', '.', 'L', 'XN2')
    t('XN2', '1', '.', 'L', 'XN2')
    t('XN2', 'M', '.', 'L', 'XN3')
    t('XN3', '0', '.', 'L', 'XN3')
    t('XN3', '1', '0', 'R', 'XN4')
    t('XN3', 'M', '.', 'R', 'XN6')
    t('XN4', '01M', '.', 'R', 'XN4')
    t('XN4', 'B', '.', 'L', 'XN5')
    t('XN5', 'M', 'B', 'L', 'XN5b')
    t('XN5b', '1', 'M', 'L', 'XN2')
    t('XN6', '0', '1', 'R', 'XN6')
    t('XN6', 'M', '.', 'R', 'XN7')
    t('XN7', '01M', '.', 'R', 'XN7')
    t('XN7', 'B', '.', 'L', 'K1')
    g.states()
    return g, halts


def tests(maxn, only_x_n=False):
    """Reference: the (n, a, b, D, Q) of every divisibility test for n = 2..maxn, and the first
    n with no solution (None if every n <= maxn has one)."""
    out = []
    for n in range(2, maxn + 1):
        found = False
        for x in range(n, n - 1 if only_x_n else 0, -1):
            a, b = 4 * x - n, n * x
            if a < 1:
                break
            y = 1
            while a * y - b <= b:
                D = a * y - b
                if D > 0:
                    out.append((n, a, b, D, b * y))
                    if (b * y) % D == 0:
                        found = True
                        break
                y += 1
            if found:
                break
        if not found:
            return out, n
    return out, None
