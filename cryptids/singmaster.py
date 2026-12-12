"""Singmaster's conjecture, full form (BBB): a machine that beeps infinitely often iff the number of
times N(a) a value a > 1 occurs in Pascal's triangle is unbounded.

It keeps a record R and, for a = 1, 2, 3, ..., matches every occurrence of a in the rows 0..a
against R's units; an occurrence beyond R's current size grows R by one unit and beeps.  So R
ends at max(R, N(a)) after a, the number of beeps is the final record, and it is finite iff N is
bounded (a = 1 contributes a constant: rows 0 and 1 hold three 1's).

Tape (4-symbol logical machine, symbols B M 0 1):

    1^R M M  row_0 row_1 ... row_a  [B copy M]
    row_n = 1^C(n,0) M 1^C(n,1) M ... 1^C(n,n) M M      (an empty block ends a row)

R sits at the left edge so it can grow leftwards.  a = C(a, a-1), the second-to-last entry of the
newest row (rows are palindromes), is copied to the end beyond a blank gap; every entry is then
compared with the copy by pairing units.

Next row: entry e_k of the last row is copied to the end twice, closing the open new entry in
between (new_k = e_(k-1) + e_k, starting from an empty open entry); copy 1 marks e_k's units 0,
copy 2 turns them to B (done).  The B's are restored to 1 afterwards.
"""
import logic

BEEP = 'BEEP'


def singmaster():
    g = logic.LTM('I0')
    t = g.t
    for i, s in enumerate('1MM1MM'):                 # R = 1, row 0
        t(f'I{i}', 'B', s, 'R', f'I{i + 1}' if i < 5 else 'BL0')
    # ---- next row ----------------------------------------------------------------------------
    t('BL0', 'B', '.', 'L', 'BL1')                    # just past the newest row
    t('BL1', 'M', '.', 'L', 'BLs')
    t('BLs', '1', '.', 'L', 'BLs')                    # find the previous row's end (M M)
    t('BLs', 'M', '.', 'L', 'BLm')
    t('BLm', '1', '.', 'L', 'BLs')
    t('BLm', 'M', '.', 'R', 'BLr')
    t('BLr', 'M', '.', 'R', 'NX')                     # at e_0 of the last row
    t('NX', '1', '0', 'R', 'AP1')                     # copy 1 of the next entry
    t('NX', 'M', '.', 'R', 'FIN')                     # row end
    t('CX', '1', '0', 'R', 'AP1')
    t('CX', 'M', '.', 'R', 'AM')                      # copy 1 done: close the new entry
    t('AP1', '01M', '.', 'R', 'AP1')
    t('AP1', 'B', '1', 'L', 'RB1')
    t('RB1', '1MB', '.', 'L', 'RB1')
    t('RB1', '0', '.', 'R', 'CX')
    t('AM', '01M', '.', 'R', 'AM')
    t('AM', 'B', 'M', 'L', 'RB2')
    t('RB2', '1MB', '.', 'L', 'RB2')
    t('RB2', '0', '.', 'L', 'RB3')
    t('RB3', '0', '.', 'L', 'RB3')
    t('RB3', 'M', '.', 'R', 'CY')
    t('CY', '0', 'B', 'R', 'CY2')                     # copy 2: 0 -> B
    t('CY2', '0', '.', 'R', 'AP2')
    t('CY2', 'M', '.', 'R', 'AP3')                    # that was the last unit
    t('AP2', '01M', '.', 'R', 'AP2')
    t('AP2', 'B', '1', 'L', 'RB4')
    t('RB4', '1MB', '.', 'L', 'RB4')
    t('RB4', '0', '.', 'L', 'RB5')
    t('RB5', '0', '.', 'L', 'RB5')
    t('RB5', 'B', '.', 'R', 'CY')
    t('AP3', '1M', '.', 'R', 'AP3')
    t('AP3', 'B', '1', 'L', 'RB6')
    t('RB6', '1M', '.', 'L', 'RB6')
    t('RB6', 'B', '.', 'R', 'RB7')
    t('RB7', 'B', '.', 'R', 'RB7')
    t('RB7', 'M', '.', 'R', 'NX')
    t('FIN', '1M', '.', 'R', 'FIN')
    t('FIN', 'B', 'M', 'R', 'FIN2')
    t('FIN2', 'B', 'M', 'L', 'RS')
    t('RS', '1M', '.', 'L', 'RS')
    t('RS', 'B', '1', 'L', 'RS1')                     # restore the last row
    t('RS1', 'B', '1', 'L', 'RS1')
    t('RS1', 'M', '.', 'L', 'RS1')
    t('RS1', '1', '.', 'R', 'CC0')
    # ---- copy a = the newest row's second-to-last entry beyond a gap --------------------------
    t('CC0', '1M', '.', 'R', 'CC0')
    t('CC0', 'B', '.', 'L', 'CC1')
    t('CC1', 'M', '.', 'L', 'CC2')
    t('CC2', 'M', '.', 'L', 'CC3')
    t('CC3', '1', '.', 'L', 'CC4')
    t('CC4', 'M', '.', 'L', 'RQ2')
    t('RQ', '1MB', '.', 'L', 'RQ')
    t('RQ', '0', '.', 'L', 'RQ2')
    t('RQ2', '0', '.', 'L', 'RQ2')
    t('RQ2', '1', '0', 'R', 'AQ')
    t('RQ2', 'M', '.', 'R', 'UN2')
    t('AQ', '01M', '.', 'R', 'AQ')
    t('AQ', 'B', '.', 'R', 'AQ2')                     # the gap
    t('AQ2', '1', '.', 'R', 'AQ2')
    t('AQ2', 'B', '1', 'L', 'RQ')
    t('UN2', '0', '1', 'R', 'UN2')
    t('UN2', 'M', '.', 'R', 'UN3')
    t('UN3', '1M', '.', 'R', 'UN3')
    t('UN3', 'B', '.', 'R', 'UN4')
    t('UN4', '1', '.', 'R', 'UN4')
    t('UN4', 'B', 'M', 'L', 'ST1')
    t('ST1', '1M', '.', 'L', 'ST1')
    t('ST1', 'B', '.', 'L', 'ST2')
    t('ST2', '01M', '.', 'L', 'ST2')
    t('ST2', 'B', '.', 'R', 'ST3')
    t('ST3', '1', '.', 'R', 'ST3')
    t('ST3', 'M', '.', 'R', 'NXE')
    # ---- compare every entry with the copy ------------------------------------------------------
    t('NXE', '1', '0', 'R', 'TC1')                    # first unit of the next entry
    t('NXE', 'M', '.', 'R', 'NXE')
    t('NXE', 'B', '.', 'R', 'DN1')                    # the gap: all entries done
    t('E1', '1', '0', 'R', 'TC1')
    t('E1', 'M', '.', 'R', 'TD1')                     # entry exhausted
    for p, nx in (('TC', 'CU'), ('TD', 'CV')):
        t(p + '1', '01M', '.', 'R', p + '1')
        t(p + '1', 'B', '.', 'R', p + '2')
        t(p + '2', '01', '.', 'R', p + '2')
        t(p + '2', 'M', '.', 'L', nx)
    t('CU', '0', '.', 'L', 'CU')
    t('CU', '1', '0', 'L', 'BK')
    t('CU', 'B', '.', 'R', 'NU1')                     # copy exhausted first: entry > a
    t('BK', '1MB', '.', 'L', 'BK')
    t('BK', '0', '.', 'R', 'E1')
    t('CV', '0', '.', 'L', 'CV')
    t('CV', '1', '.', 'R', 'NU1')                     # entry < a
    t('CV', 'B', '.', 'R', 'EU1')                     # entry == a
    t('NU1', '0', '1', 'R', 'NU1')
    t('NU1', '1', '.', 'R', 'NU1')
    t('NU1', 'M', '.', 'L', 'NU2')
    t('NU2', '1MB', '.', 'L', 'NU2')
    t('NU2', '0', '1', 'L', 'NU3')
    t('NU3', '0', '1', 'L', 'NU3')
    t('NU3', 'M', '.', 'R', 'NU4')
    t('NU4', '1', '.', 'R', 'NU4')
    t('NU4', 'M', '.', 'R', 'NXE')
    t('EU1', '0', '1', 'R', 'EU1')
    t('EU1', 'M', '.', 'L', 'EU2')
    t('EU2', '1', '.', 'L', 'EU2')
    t('EU2', 'B', '.', 'L', 'EU3')
    t('EU3', '01M', '.', 'L', 'EU3')
    t('EU3', 'B', '.', 'R', 'RR')
    t('RR', '0', '.', 'R', 'RR')                      # use up a unit of R ...
    t('RR', '1', '0', 'R', 'RB')
    t('RR', 'M', '.', 'L', 'GROW')                    # ... or grow R by one and beep
    t('GROW', '0', '.', 'L', 'GROW')
    t('GROW', 'B', '0', 'R', BEEP)
    t(BEEP, '0', '.', 'R', 'RB')
    t('RB', '01', '.', 'R', 'RB')
    t('RB', 'M', '.', 'R', 'RB2x')
    t('RB2x', 'M', '.', 'R', 'RB3x')
    t('RB3x', '1M', '.', 'R', 'RB3x')
    t('RB3x', '0', '1', 'R', 'EV')
    t('EV', '0', '1', 'R', 'EV')
    t('EV', 'M', '.', 'R', 'NXE')
    # ---- a done: erase the copy, clear R's marks, next row --------------------------------------
    t('DN1', '1', 'B', 'R', 'DN1')
    t('DN1', 'M', 'B', 'L', 'DN2')
    t('DN2', 'B', '.', 'L', 'DN2')
    t('DN2', 'M', '.', 'L', 'DN3')
    t('DN3', '0', '1', 'L', 'DN3')
    t('DN3', '1M', '.', 'L', 'DN3')
    t('DN3', 'B', '.', 'R', 'DN4')
    t('DN4', '1M', '.', 'R', 'DN4')
    t('DN4', 'B', '.', 'L', 'BL1')
    g.beep = BEEP
    g.states()
    return g


def multiplicity(a):
    """N(a): occurrences of a in rows 0..a of Pascal's triangle (all of them for a >= 2)."""
    from math import comb
    return sum(comb(n, k) == a for n in range(a + 1) for k in range(n + 1))


def reference_beeps(amax):
    """(a, record) at each beep, for a = 1..amax."""
    out, R = [], 1
    for a in range(1, amax + 1):
        N = multiplicity(a)
        while R < N:
            R += 1
            out.append((a, R))
    return out
