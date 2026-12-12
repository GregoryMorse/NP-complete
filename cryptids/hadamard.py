"""Hadamard (BB): a 4-symbol logical machine that halts iff some order n = 4, 8, 12, ... has no
Hadamard matrix (the conjecture: every multiple of 4 has one).

For each n every n x n matrix over {+1, -1} is tried, as an n^2-bit counter from 0 upwards;
one whose rows are pairwise orthogonal is a Hadamard matrix (next n).  If the counter
overflows, n has none: HALT.

Tape (blank elsewhere):

    T M N  M f v m v m ... v m  M f v m ... v m  ...       (n rows of n entries)

  T     signed unary tally (0 = -1, 1 = +1, opposite units cancel) at the left end;
  N     n in unary (1's; marked 0 while the matrix is built);
  rows  M, a flag f (1 = one of the two rows being compared), then n pairs: v = the entry
        (0 / 1 for +1 / -1) and m = a mark (1 = compared / copied).

  build     row 1 gets a pair per unit of N; each further unit of N appends a row with a pair
            per pair of row 1 (marks m); then rows 1 and 2 are flagged;
  compare   column by column: the first unmarked pair of the first flagged row against that of
            the second; agreement adds +1 to T, disagreement -1; rows i, j are orthogonal iff
            T is empty at the end;
  next pair j moves down a row; past the last row i moves down a row and j = i + 1; past
            that: every pair is orthogonal -> next n: the matrix is overwritten by N += 4 and
            erased;
  next      T, flags and marks are cleared and the counter (the v's; row 1's first entry is
            the most significant) is incremented from the right end; a carry out of the first
            entry reaches N's last unit: HALT.
"""
import logic


def hadamard(n0=4):
    """n0 = 3 (a test oracle): an odd order has no Hadamard matrix, so it halts after 2^9
    candidates."""
    g = logic.LTM('I0')
    t = g.t
    cells = 'M' + '1' * n0
    for i, c in enumerate(cells):
        t(f'I{i}', 'B', c, 'R', 'BA' if i == len(cells) - 1 else f'I{i + 1}')
    # ---- build: row 1, one pair per unit of N --------------------------------------------------
    t('BA', 'B', 'M', 'R', 'BA2')
    t('BA2', 'B', '0', 'L', 'R1')
    t('R1', '01M', '.', 'L', 'R1')
    t('R1', 'B', '.', 'R', 'R1t')
    t('R1t', 'M', '.', 'R', 'R1n')
    t('R1n', '0', '.', 'R', 'R1n')
    t('R1n', '1', '0', 'R', 'R1a')
    t('R1n', 'M', '.', 'L', 'RS')
    t('R1a', '01M', '.', 'R', 'R1a')
    t('R1a', 'B', '0', 'R', 'R1b')
    t('R1b', 'B', '0', 'L', 'R1')
    t('RS', '0', '1', 'L', 'RS')
    t('RS', 'M', '.', 'R', 'RS2')
    t('RS2', '1', '0', 'L', 'RW')                 # row 1 is N's first unit
    # ---- build: a row per further unit of N, copying row 1's length ----------------------------
    t('RW', '01M', '.', 'L', 'RW')
    t('RW', 'B', '.', 'R', 'RWt')
    t('RWt', 'M', '.', 'R', 'RWn')
    t('RWn', '0', '.', 'R', 'RWn')
    t('RWn', '1', '0', 'R', 'RWa')
    t('RWn', 'M', '.', 'L', 'RN')
    t('RWa', '01M', '.', 'R', 'RWa')
    t('RWa', 'B', 'M', 'R', 'RWb')
    t('RWb', 'B', '0', 'L', 'CPY')
    t('CPY', '01M', '.', 'L', 'CPY')
    t('CPY', 'B', '.', 'R', 'CPt')
    t('CPt', 'M', '.', 'R', 'CPn')
    t('CPn', '01', '.', 'R', 'CPn')
    t('CPn', 'M', '.', 'R', 'CPf')
    t('CPf', '01', '.', 'R', 'CPv')
    t('CPv', '01', '.', 'R', 'CPm')
    t('CPv', 'M', '.', 'L', 'UN')                 # row 1 copied: unmark it
    t('CPm', '1', '.', 'R', 'CPv')
    t('CPm', '0', '1', 'R', 'CPa')
    t('CPa', '01M', '.', 'R', 'CPa')
    t('CPa', 'B', '0', 'R', 'CPb')
    t('CPb', 'B', '0', 'L', 'CPY')
    t('UN', '01', '0', 'L', 'UNv')                # (f is 0 too)
    t('UNv', '01', '.', 'L', 'UN')
    t('UNv', 'M', '.', 'L', 'RW')
    t('RN', '0', '1', 'L', 'RN')                  # N restored ...
    t('RN', 'M', '.', 'R', 'SF1')
    # ... rows 1 and 2 flagged
    t('SF1', '1', '.', 'R', 'SF1')
    t('SF1', 'M', '.', 'R', 'SF2')
    t('SF2', '0', '1', 'R', 'SF3')
    t('SF3', '01', '.', 'R', 'SF3')
    t('SF3', 'M', '.', 'R', 'SF4')
    t('SF4', '0', '1', 'L', 'CA')
    # ---- compare the flagged rows ---------------------------------------------------------------
    t('CA', '01M', '.', 'L', 'CA')
    t('CA', 'B', '.', 'R', 'CAt')
    t('CAt', '01', '.', 'R', 'CAt')
    t('CAt', 'M', '.', 'R', 'CAn')
    t('CAn', '1', '.', 'R', 'CAn')
    t('CAn', 'M', '.', 'R', 'CAf')
    t('CAf', '0', '.', 'R', 'CAs')
    t('CAf', '1', '.', 'R', 'CAv')
    t('CAs', '01', '.', 'R', 'CAs')
    t('CAs', 'M', '.', 'R', 'CAf')
    for a in '01':
        t('CAv', a, '.', 'R', f'CAm{a}')
    t('CAv', 'M', '.', 'L', 'CHK')                # row i used up
    for a in '01':
        t(f'CAm{a}', '1', '.', 'R', 'CAv')
        t(f'CAm{a}', '0', '1', 'R', f'CB{a}')
        t(f'CB{a}', '01', '.', 'R', f'CB{a}')
        t(f'CB{a}', 'M', '.', 'R', f'CBf{a}')
        t(f'CBf{a}', '0', '.', 'R', f'CB{a}')
        t(f'CBf{a}', '1', '.', 'R', f'CBv{a}')
        for b in '01':
            t(f'CBv{a}', b, '.', 'R', f'CBm{a}{b}')
            t(f'CBm{a}{b}', '1', '.', 'R', f'CBv{a}')
            t(f'CBm{a}{b}', '0', '1', 'L', 'TP' if a == b else 'TN')
    # T += 1 / T -= 1
    for u, x, y in (('TP', '1', '0'), ('TN', '0', '1')):
        t(u, '01M', '.', 'L', u)
        t(u, 'B', '.', 'R', u + '2')
        t(u + '2', y, 'B', 'R', 'CAt')            # cancel an opposite unit
        t(u + '2', x + 'M', '.', 'L', u + '3')
        t(u + '3', 'B', x, 'R', 'CAt')
    # ---- rows i, j done: T empty? -----------------------------------------------------------------
    t('CHK', '01M', '.', 'L', 'CHK')
    t('CHK', 'B', '.', 'R', 'CHK2')
    t('CHK2', 'M', '.', 'R', 'UMn')               # orthogonal
    t('CHK2', '01', 'B', 'R', 'FL')               # not: next matrix
    # ---- next matrix: clear T, flags and marks, increment ----------------------------------------
    t('FL', '01', 'B', 'R', 'FL')
    t('FL', 'M', '.', 'R', 'FL2')
    t('FL2', '1', '.', 'R', 'FL2')
    t('FL2', 'M', '.', 'R', 'CLf')
    t('CLf', '01', '0', 'R', 'CLv')
    t('CLv', '01', '.', 'R', 'CLm')
    t('CLv', 'M', '.', 'R', 'CLf')
    t('CLv', 'B', '.', 'L', 'INCx')
    t('CLm', '01', '0', 'R', 'CLv')
    t('INCx', '01', '.', 'L', 'INCv')
    t('INCv', '0', '1', 'L', 'INCD')
    t('INCv', '1', '0', 'L', 'INCx')
    t('INCv', 'M', '.', 'L', 'INCz')
    t('INCz', '0', '.', 'L', 'INCv')              # the previous row's last mark
    # (INCz, 1): N's last unit: the counter overflowed -> HALT
    t('INCD', '01M', '.', 'L', 'INCD')
    t('INCD', 'B', '.', 'R', 'INCD2')
    t('INCD2', 'M', '.', 'R', 'SF1')
    # ---- orthogonal: clear the marks, next pair ----------------------------------------------------
    t('UMn', '1', '.', 'R', 'UMn')
    t('UMn', 'M', '.', 'R', 'UMf')
    t('UMf', '01', '.', 'R', 'UMv')
    t('UMv', '01', '.', 'R', 'UMm')
    t('UMv', 'M', '.', 'R', 'UMf')
    t('UMv', 'B', '.', 'L', 'ADV')
    t('UMm', '01', '0', 'R', 'UMv')
    t('ADV', '01M', '.', 'L', 'ADV')
    t('ADV', 'B', '.', 'R', 'ADt')
    t('ADt', 'M', '.', 'R', 'ADn')
    t('ADn', '1', '.', 'R', 'ADn')
    t('ADn', 'M', '.', 'R', 'ADf')
    t('ADf', '0', '.', 'R', 'ADs')
    t('ADf', '1', '.', 'R', 'ADs2')               # row i
    t('ADs', '01', '.', 'R', 'ADs')
    t('ADs', 'M', '.', 'R', 'ADf')
    t('ADs2', '01', '.', 'R', 'ADs2')
    t('ADs2', 'M', '.', 'R', 'ADg')
    t('ADg', '0', '.', 'R', 'ADs2')
    t('ADg', '1', '0', 'R', 'ADh')                # row j: unflag it ...
    t('ADh', '01', '.', 'R', 'ADh')
    t('ADh', 'M', '.', 'R', 'ADk')
    t('ADh', 'B', '.', 'L', 'ADL')
    t('ADk', '01', '1', 'L', 'CA')                # ... and flag the next row
    t('ADL', '01M', '.', 'L', 'ADL')              # j was the last row: i moves down
    t('ADL', 'B', '.', 'R', 'AL1')
    t('AL1', 'M', '.', 'R', 'AL2')
    t('AL2', '1', '.', 'R', 'AL2')
    t('AL2', 'M', '.', 'R', 'AL3')
    t('AL3', '0', '.', 'R', 'AL4')
    t('AL3', '1', '0', 'R', 'AL5')
    t('AL4', '01', '.', 'R', 'AL4')
    t('AL4', 'M', '.', 'R', 'AL3')
    t('AL5', '01', '.', 'R', 'AL5')
    t('AL5', 'M', '.', 'R', 'AL6')
    t('AL6', '01', '1', 'R', 'AL7')
    t('AL7', '01', '.', 'R', 'AL7')
    t('AL7', 'M', '.', 'R', 'AL8')
    t('AL7', 'B', '.', 'L', 'SU')                 # i was the last but one: a Hadamard matrix
    t('AL8', '01', '1', 'L', 'CA')
    # ---- next n: N += 4 over the matrix, the rest erased, rebuild -----------------------------------
    t('SU', '01M', '.', 'L', 'SU')
    t('SU', 'B', '.', 'R', 'SU1')
    t('SU1', 'M', '.', 'R', 'SU2')
    t('SU2', '1', '.', 'R', 'SU2')
    t('SU2', 'M', '1', 'R', 'SU3')
    t('SU3', '01M', '1', 'R', 'SU4')
    t('SU4', '01M', '1', 'R', 'SU5')
    t('SU5', '01M', '1', 'R', 'SU6')
    t('SU6', '01M', 'B', 'R', 'SU6')
    t('SU6', 'B', '.', 'L', 'SU8')
    t('SU8', 'B', '.', 'L', 'SU8')
    t('SU8', '1', '.', 'R', 'BA')
    g.states()
    return g, {('INCz', '1')}


def candidates(n, count):
    """Reference: the first `count` candidate matrices for order n (row lists of 0/1)."""
    for x in range(count):
        bits = [(x >> (n * n - 1 - k)) & 1 for k in range(n * n)]
        yield [bits[r * n:(r + 1) * n] for r in range(n)]


def is_hadamard(rows):
    return all(sum(1 if a == b else -1 for a, b in zip(r, s)) == 0
               for i, r in enumerate(rows) for s in rows[i + 1:])


def first_hadamard(n, limit):
    for x, rows in enumerate(candidates(n, limit)):
        if is_hadamard(rows):
            return x
    return None
