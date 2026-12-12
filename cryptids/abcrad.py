"""abc conjecture (BBBB, the flagship), hand-designed: a beep/boop machine that pseudoquasihalts
iff abc is false.

Form used.  For a coprime triple a + b = c with r = rad(abc) < c, let n0 be the least n >= 1 with
c^n > r^(n+1) (it exists because c > r).  The machine outputs n0 + 1 (that many beeps, then a boop)
for every such triple, walking every composition a + b = c, c = 2, 3, ...  Triples with c <= r
output nothing.

  * abc false: for some n infinitely many triples have c^n > r^(n+1) (quality > 1 + 1/n), each with
    n0 <= n, so some value in 2..n+1 is output infinitely often -> pseudoquasihalts.
  * abc true: a value m + 1 is output only for triples with c^m > r^(m+1), finitely many for each
    m -> every value is output finitely often -> does not pseudoquasihalt.

"For each n finitely many triples with c^n > r^(n+1)" is equivalent to the "for all n there is K
with c^n <= K r^(n+1)" form (one direction is immediate; the other uses a smaller exponent and
the finiteness of S-unit equations), so this is the full abc conjecture.

Tape (4-symbol logical machine, symbols B M 0 1); E is the composition, W the work area:

    E = M 1^a M 1^b M        (left wall, middle wall, ET = E's terminator)
    W, in turn:
      coprimality   1^a M 1^b M           subtractive Euclid (deleted units become B)
      radical       1^c M x M [gap] d M d' M
                    x = abc, reduced in place: while d^2 | x, x := x/d (d' tracks q mod d);
                    stops once d > x, leaving x = rad(abc)
      power         c M r M [gap] L M R M     L = c^n, R = r^(n+1); one shared multiplier
                    (the operand X is marked by a single 0 "cursor" in c or in r) appends X*L
                    at the end and erases L, so the four-block shape is preserved

Blocks in the power stage may carry leading B's (erased cells merge into the gap).
"""
import logic

BEEP, BOOP = 'BEEP', 'BOOP'


def machine(oracle=False):
    """oracle=True enters the power loop at the c-multiply, so it tests c^n > r^n instead and
    outputs 1 for every coprime triple with c > rad(abc) (a fast test of everything else)."""
    g = logic.LTM('I0')
    t = g.t
    # ---- init: M 1 M 1 M  (a = b = 1) -------------------------------------------------------
    for i, s in enumerate('M1M1'):
        t(f'I{i}', 'B', s, 'R', f'I{i + 1}')
    t('I4', 'B', 'M', 'L', 'A0')
    # ---- coprimality: copy a, b into W, then subtractive Euclid --------------------------------
    t('A0', '1M', '.', 'L', 'A0')
    t('A0', 'B', '.', 'R', 'CA')
    t('CA', 'M', '.', 'R', 'CAa')
    t('CAa', '0', '.', 'R', 'CAa')
    t('CAa', '1', '0', 'R', 'GA1')
    t('CAa', 'M', '.', 'R', 'CAbf')
    t('CAbf', '1', '0', 'R', 'GM1')            # first unit of b: append "M1"
    t('CAbf', '0', '.', 'R', 'CAb')
    t('CAb', '0', '.', 'R', 'CAb')
    t('CAb', '1', '0', 'R', 'GA1')
    t('CAb', 'M', '.', 'R', 'GE')
    t('GA1', '01M', '.', 'R', 'GA1')
    t('GA1', 'B', '1', 'L', 'RT')
    t('GM1', '01M', '.', 'R', 'GM1')
    t('GM1', 'B', 'M', 'R', 'GA2')
    t('GA2', 'B', '1', 'L', 'RT')
    t('RT', '01M', '.', 'L', 'RT')
    t('RT', 'B', '.', 'R', 'CA')
    t('GE', '1M', '.', 'R', 'GE')
    t('GE', 'B', 'M', 'L', 'UN')
    t('UN', '0', '1', 'L', 'UN')
    t('UN', '1M', '.', 'L', 'UN')
    t('UN', 'B', '.', 'R', 'W0')
    t('W0', 'M', '.', 'R', 'W1')
    t('W1', '1', '.', 'R', 'W1')
    t('W1', 'M', '.', 'R', 'W2')
    t('W2', '1', '.', 'R', 'W2')
    t('W2', 'M', '.', 'R', 'EUu')
    # Euclid on u M v M: pair a unit of u with a unit of v until one runs out
    t('EUu', 'B0', '.', 'R', 'EUu')
    t('EUu', '1', '0', 'R', 'EV')
    t('EUu', 'M', '.', 'R', 'EXu')             # u exhausted
    t('EV', '01B', '.', 'R', 'EV')
    t('EV', 'M', '.', 'R', 'EV2')
    t('EV2', '0B', '.', 'R', 'EV2')
    t('EV2', '1', '0', 'L', 'EB')
    t('EV2', 'M', '.', 'L', 'EXv')             # v exhausted: u > v
    t('EB', '01B', '.', 'L', 'EB')
    t('EB', 'M', '.', 'L', 'EB2')
    t('EB2', '01B', '.', 'L', 'EB2')
    t('EB2', 'M', '.', 'R', 'EUu')
    t('EXu', '0B', '.', 'R', 'EXu')
    t('EXu', '1', '.', 'L', 'SV')              # v > u: v -= u
    t('EXu', 'M', '.', 'L', 'EQ')              # u == v == gcd
    t('SV', '0', 'B', 'L', 'SV')
    t('SV', 'B', '.', 'L', 'SV')
    t('SV', 'M', '.', 'L', 'SV2')
    t('SV2', '0', '1', 'L', 'SV2')
    t('SV2', 'B', '.', 'L', 'SV2')
    t('SV2', 'M', '.', 'R', 'EUu')
    t('EXv', '0', '1', 'L', 'EXv')             # u -= v (the extra marked u unit survives)
    t('EXv', 'B', '.', 'L', 'EXv')
    t('EXv', 'M', '.', 'L', 'XV2')
    t('XV2', '1', '.', 'L', 'XV2')
    t('XV2', '0', '1', 'L', 'XV3')
    t('XV3', '0', 'B', 'L', 'XV3')
    t('XV3', 'B', '.', 'L', 'XV3')
    t('XV3', 'M', '.', 'R', 'EUu')
    t('EQ', '0B', '.', 'L', 'EQ')
    t('EQ', 'M', '.', 'L', 'Z0')
    t('Z0', '0', '.', 'L', 'Z1')
    t('Z1', 'BM', '.', 'R', 'ECP1')            # gcd 1
    t('Z1', '0', '.', 'L', 'NCa')              # gcd >= 2
    t('NCa', '0B', '.', 'L', 'NCa')
    t('NCa', 'M', '.', 'R', 'ENC1')
    for p, nxt in (('ECP', 'XE0'), ('ENC', 'NX0')):
        t(p + '1', '01B', 'B', 'R', p + '1')
        t(p + '1', 'M', 'B', 'R', p + '2')
        t(p + '2', '01B', 'B', 'R', p + '2')
        t(p + '2', 'M', 'B', 'L', nxt)
    # ---- c := a + b, then x := a*b*c ----------------------------------------------------------
    t('XE0', 'B', '.', 'L', 'XE0')
    t('XE0', 'M', '.', 'L', 'XE1')
    t('XE1', '1M', '.', 'L', 'XE1')
    t('XE1', 'B', '.', 'R', 'CC')
    t('CC', 'M', '.', 'R', 'CCa')
    t('CCa', '0', '.', 'R', 'CCa')
    t('CCa', '1', '0', 'R', 'GC1')
    t('CCa', 'M', '.', 'R', 'CCb')
    t('CCb', '0', '.', 'R', 'CCb')
    t('CCb', '1', '0', 'R', 'GC1')
    t('CCb', 'M', '.', 'R', 'GCE')
    t('GC1', '01M', '.', 'R', 'GC1')
    t('GC1', 'B', '1', 'L', 'RC')
    t('RC', '01M', '.', 'L', 'RC')
    t('RC', 'B', '.', 'R', 'CC')
    t('GCE', '1', '.', 'R', 'GCE')
    t('GCE', 'B', 'M', 'L', 'UC0')
    t('UC0', '0', '1', 'L', 'UC0')
    t('UC0', '1M', '.', 'L', 'UC0')
    t('UC0', 'B', '.', 'R', 'XO0')
    t('XO0', 'M', '.', 'R', 'XOa')
    t('XOa', '0', '.', 'R', 'XOa')
    t('XOa', '1', '0', 'R', 'XM')
    t('XOa', 'M', '.', 'L', 'UAa')             # a exhausted
    t('XM', '1', '.', 'R', 'XM')
    t('XM', 'M', '.', 'R', 'XMb')
    t('XMb', '0', '.', 'R', 'XMb')
    t('XMb', '1', '0', 'R', 'XI')
    t('XMb', 'M', '.', 'L', 'UBb')             # b exhausted
    t('XI', '1', '.', 'R', 'XI')
    t('XI', 'M', '.', 'R', 'XIc')
    t('XIc', '0', '.', 'R', 'XIc')
    t('XIc', '1', '0', 'R', 'XG')
    t('XIc', 'M', '.', 'L', 'UCc')             # c exhausted
    t('XG', '01M', '.', 'R', 'XG')
    t('XG', 'B', '1', 'L', 'XR')
    t('XR', '1M', '.', 'L', 'XR')
    t('XR', '0', '.', 'R', 'XIc')
    t('UCc', '0', '1', 'L', 'UCc')
    t('UCc', 'M', '.', 'L', 'XB1')
    t('XB1', '01', '.', 'L', 'XB1')
    t('XB1', 'M', '.', 'R', 'XMb')
    t('UBb', '0', '1', 'L', 'UBb')
    t('UBb', 'M', '.', 'L', 'XA1')
    t('XA1', '01', '.', 'L', 'XA1')
    t('XA1', 'M', '.', 'R', 'XOa')
    t('UAa', '0', '1', 'L', 'UAa')
    t('UAa', 'M', '.', 'R', 'XE')
    t('XE', '1M', '.', 'R', 'XE')
    t('XE', 'B', 'M', 'R', 'D0')               # x's terminator, then d = d' = 1 (holes at 0)
    t('D0', 'B', '0', 'R', 'D1')
    t('D1', 'B', 'M', 'R', 'D2')
    t('D2', 'B', '0', 'R', 'D3')
    t('D3', 'B', 'M', 'L', 'D4')
    t('D4', '0', '.', 'L', 'D5')
    t('D5', 'M', '.', 'L', 'INC1')
    # ---- radical: passes over x with the trial divisor d -------------------------------------
    t('SF', 'B0', '.', 'R', 'SF')              # next unprocessed unit of x
    t('SF', '1', '.', 'R', 'SG')
    t('SF', 'M', '.', 'R', 'SE1')              # pass over
    t('SG', '1', '.', 'R', 'SG')
    t('SG', 'M', '.', 'R', 'SGp')
    t('SGp', 'B', '.', 'R', 'SGp')
    t('SGp', '1', '.', 'R', 'SH')
    t('SGp', '0', '1', 'R', 'SN')
    t('SH', '1', '.', 'R', 'SH')
    t('SH', '0', '1', 'R', 'SN')
    t('SN', '1', '0', 'L', 'RD2')              # hole advanced: the unit is deleted
    t('SN', 'M', '.', 'L', 'SW')               # wrap: the unit is kept (a unit of q)
    t('SW', '1', '.', 'L', 'SW')
    t('SW', 'BM', '.', 'R', 'SW2')
    t('SW2', '1', '0', 'R', 'SD')
    t('SD', '1', '.', 'R', 'SD')
    t('SD', 'M', '.', 'R', 'SDH')
    t('SDH', '1', '.', 'R', 'SDH')
    t('SDH', '0', '1', 'R', 'SDN')
    t('SDN', '1', '0', 'L', 'RK1')
    t('SDN', 'M', '.', 'L', 'SDW')
    t('SDW', '1', '.', 'L', 'SDW')
    t('SDW', 'M', '.', 'R', 'SDW2')
    t('SDW2', '1', '0', 'L', 'RK1')
    t('RK1', '01', '.', 'L', 'RK1')
    t('RK1', 'M', '.', 'L', 'RK2')
    for p, w in (('RK', '0'), ('RD', 'B')):
        t(p + '2', '01', '.', 'L', p + '2')
        t(p + '2', 'B', '.', 'L', p + '3')
        t(p + '2', 'M', '.', 'L', p + '4')
        t(p + '3', 'B', '.', 'L', p + '3')
        t(p + '3', 'M', '.', 'L', p + '4')
        t(p + '4', '1', '.', 'L', p + '4')
        t(p + '4', 'B0M', '.', 'R', p + '5')
        t(p + '5', '1', w, 'R', 'SF')
    t('SE1', 'B', '.', 'R', 'SE1')
    t('SE1', '0', '.', 'R', 'SE2')             # d | x
    t('SE1', '1', '.', 'L', 'FD3')
    t('SE2', '1', '.', 'R', 'SE2')
    t('SE2', 'M', '.', 'R', 'SE3')
    t('SE3', '0', '.', 'L', 'SU1')             # d | q too: x := q
    t('SE3', '1', '.', 'L', 'FD1')
    t('SU1', 'M', '.', 'L', 'SU2')
    t('SU2', '01', '.', 'L', 'SU2')
    t('SU2', 'B', '.', 'L', 'SU3')
    t('SU2', 'M', '.', 'L', 'SU4')
    t('SU3', 'B', '.', 'L', 'SU3')
    t('SU3', 'M', '.', 'L', 'SU4')
    t('SU4', '0', '1', 'L', 'SU4')
    t('SU4', 'B', '.', 'L', 'SU4')
    t('SU4', 'M', '.', 'R', 'SU5')
    t('SU5', '1B', '.', 'R', 'SU5')
    t('SU5', 'M', '.', 'L', 'CP2')
    # compaction of x (remove the B's), terminator moving left
    t('CP1', 'M', '.', 'L', 'CP2')
    t('CP2', 'B', 'M', 'R', 'CP3')
    t('CP2', '1', '.', 'L', 'CP4')
    t('CP3', 'M', 'B', 'L', 'CP1')
    t('CP4', '1B', '.', 'L', 'CP4')
    t('CP4', 'M', '.', 'R', 'CP5')
    t('CP5', '1', '.', 'R', 'CP5')
    t('CP5', 'B', '1', 'R', 'CP6')
    t('CP5', 'M', '.', 'L', 'SFL')
    t('CP6', '1B', '.', 'R', 'CP6')
    t('CP6', 'M', '.', 'L', 'CP7')
    t('CP7', '1', 'B', 'R', 'CP1')
    t('SFL', '1', '.', 'L', 'SFL')
    t('SFL', 'M', '.', 'R', 'SF')
    t('FD1', 'M', '.', 'L', 'FD2')
    t('FD2', '01', '.', 'L', 'FD2')
    t('FD2', 'B', '.', 'L', 'FD3')
    t('FD2', 'M', '.', 'L', 'FR0')
    t('FD3', 'B', '.', 'L', 'FD3')
    t('FD3', 'M', '.', 'L', 'FR0')
    t('FR0', 'B', '1', 'L', 'FR0')             # restore x; FR1 once a kept unit is seen
    t('FR0', '0', '1', 'L', 'FR1')
    t('FR0', 'M', '.', 'R', 'TM1')             # no unit kept: d > x, x = rad(abc)
    t('FR1', 'B0', '1', 'L', 'FR1')
    t('FR1', 'M', '.', 'R', 'INC0')
    # d++, d'++ (both at the end of the tape), holes reset to position 0
    t('INC0', '1', '.', 'R', 'INC0')
    t('INC0', 'M', '.', 'R', 'INC1')
    t('INC1', 'B', '.', 'R', 'INC1')
    t('INC1', '01', '0', 'R', 'IN2')
    t('IN2', '01', '1', 'R', 'IN2')
    t('IN2', 'M', '1', 'R', 'IN3')
    t('IN3', '01', 'M', 'R', 'IN4')
    t('IN4', '01', '0', 'R', 'IN5')
    t('IN4', 'M', '0', 'R', 'IN5b')
    t('IN5', '01', '1', 'R', 'IN5')
    t('IN5', 'M', '1', 'R', 'IN6')
    t('IN6', 'B', '1', 'R', 'IN7')
    t('IN5b', 'B', '1', 'R', 'IN7')
    t('IN7', 'B', 'M', 'L', 'IB1')
    t('IB1', '01', '.', 'L', 'IB1')
    t('IB1', 'M', '.', 'L', 'IB2')
    t('IB2', '01', '.', 'L', 'IB2')
    t('IB2', 'B', '.', 'L', 'IB3')
    t('IB2', 'M', '.', 'L', 'SFL')
    t('IB3', 'B', '.', 'L', 'IB3')
    t('IB3', 'M', '.', 'L', 'SFL')
    # ---- radical done: d, d' become L = R = 1; check c > r -----------------------------------
    t('TM1', '1', '.', 'R', 'TM1')
    t('TM1', 'M', '.', 'R', 'TM2')
    t('TM2', 'B', '.', 'R', 'TM2')
    t('TM2', '01', 'B', 'R', 'TM3')
    t('TM3', '01', 'B', 'R', 'TM3')
    t('TM3', 'M', '.', 'L', 'TM4')
    t('TM4', 'B', '1', 'R', 'TM5')
    t('TM5', 'M', '.', 'R', 'TM6')
    t('TM6', '01', 'B', 'R', 'TM6')
    t('TM6', 'M', '.', 'L', 'TM7')
    t('TM7', 'B', '1', 'L', 'PG1')
    t('PG1', 'B', '.', 'L', 'PG1')
    t('PG1', 'M', '.', 'L', 'PG2')
    t('PG2', '1B', '.', 'L', 'PG2')
    t('PG2', 'M', '.', 'L', 'PR')
    t('PR', '0', '.', 'L', 'PR')               # pair r's units (from the right) with c's
    t('PR', '1', '0', 'L', 'PCg')
    t('PR', 'M', '.', 'L', 'PX')               # r exhausted
    t('PCg', '01', '.', 'L', 'PCg')
    t('PCg', 'M', '.', 'L', 'PC')
    t('PC', '0', '.', 'L', 'PC')
    t('PC', '1', '0', 'R', 'PB')
    t('PC', 'M', '.', 'R', 'SK2')              # c exhausted: c < r, skip
    t('PB', '01', '.', 'R', 'PB')
    t('PB', 'M', '.', 'R', 'PB2')
    t('PB2', '1', '.', 'R', 'PB2')
    t('PB2', '0M', '.', 'L', 'PR')
    t('PX', '0', '.', 'L', 'PX')
    t('PX', 'M', '.', 'R', 'SK2')              # c == r, skip
    if not oracle:
        t('PX', '1', '.', 'R', 'PU1')          # c > r: cursor at r[0], R := R*r first
        t('PU1', '0', '1', 'R', 'PU1')
        t('PU1', '1', '.', 'R', 'PU1')
        t('PU1', 'M', '.', 'R', 'PU2')
        t('PU2', '0', '.', 'R', 'PU3')
        t('PU3', '0', '1', 'R', 'PU3')
        t('PU3', 'M', '.', 'R', 'MA')
    else:
        t('PX', '1', '.', 'R', 'PU1')          # cursor at c[0], L := L*c first
        t('PU1', '0', '1', 'R', 'PU1')
        t('PU1', '1', '.', 'R', 'PU1')
        t('PU1', 'M', '.', 'R', 'PU2')
        t('PU2', '0', '1', 'R', 'PU2')
        t('PU2', 'M', '.', 'L', 'PU3')
        t('PU3', '1', '.', 'L', 'PU3')
        t('PU3', 'M', '.', 'L', 'PU4')
        t('PU4', '1', '.', 'L', 'PU4')
        t('PU4', 'M', '.', 'R', 'PU5')
        t('PU5', '1', '0', 'R', 'MA')
    # skip: erase W rightwards from ET
    t('SK2', '01', 'B', 'R', 'SK2')
    t('SK2', 'M', 'B', 'R', 'SK3')
    t('SK3', '01', 'B', 'R', 'SK3')
    t('SK3', 'M', 'B', 'R', 'SK4')
    t('SK4', '01B', 'B', 'R', 'SK4')
    t('SK4', 'M', 'B', 'R', 'SK5')
    t('SK5', '01B', 'B', 'R', 'SK5')
    t('SK5', 'M', 'B', 'L', 'NX0')
    # ---- power loop: shared multiplier  L := X * L (X = the block holding the cursor) --------
    t('MA', '01M', '.', 'R', 'MA')
    t('MA', 'B', '.', 'R', 'MB')
    t('MB', 'B', '.', 'R', 'MB')
    t('MB', '1', 'B', 'L', 'MC1')              # take a unit of L
    t('MB', 'M', 'B', 'R', 'MF')               # L used up
    t('MC1', '1MB', '.', 'L', 'MC1')
    t('MC1', '0', '.', 'R', 'MG1')
    t('MG1', '01M', '.', 'R', 'MG1')           # append one unit at the end
    t('MG1', 'B', '.', 'R', 'MG2')
    t('MG2', 'B', '.', 'R', 'MG2')
    t('MG2', '1', '.', 'R', 'MG3')
    t('MG2', 'M', '.', 'R', 'MG4')
    t('MG3', '1', '.', 'R', 'MG3')
    t('MG3', 'M', '.', 'R', 'MG4')
    t('MG4', 'B1', '.', 'R', 'MG4')
    t('MG4', 'M', '.', 'R', 'MG5')
    t('MG5', '1', '.', 'R', 'MG5')
    t('MG5', 'B', '1', 'L', 'MC2')
    t('MC2', '1MB', '.', 'L', 'MC2')
    t('MC2', '0', '1', 'R', 'ME')
    t('ME', '1', '0', 'R', 'MG1')              # cursor advanced
    t('ME', 'M', '.', 'L', 'MW')               # cursor wrapped: X copied once
    t('MW', '1', '.', 'L', 'MW')
    t('MW', 'M', '.', 'R', 'MW2')
    t('MW2', '1', '0', 'R', 'MA')
    t('MF', 'B1', '.', 'R', 'MF')
    t('MF', 'M', '.', 'R', 'MF2')
    t('MF2', '1', '.', 'R', 'MF2')
    t('MF2', 'B', 'M', 'L', 'MX1')
    t('MX1', '1MB', '.', 'L', 'MX1')           # which block holds the cursor?
    t('MX1', '0', '.', 'R', 'MX2')
    t('MX2', '1', '.', 'R', 'MX2')
    t('MX2', 'M', '.', 'R', 'MX3')
    t('MX3', '1', '0', 'L', 'SW1')             # it was c: move the cursor to r, multiply again
    t('MX3', 'B', '.', 'L', 'SX2')             # it was r: move the cursor to c, beep, compare
    t('SW1', 'M', '.', 'L', 'SW1b')
    t('SW1b', '1', '.', 'L', 'SW1b')
    t('SW1b', '0', '1', 'R', 'MA')
    t('SX2', 'M', '.', 'L', 'SX2b')
    t('SX2b', '1', '.', 'L', 'SX2b')
    t('SX2b', '0', '1', 'L', 'SX2c')
    t('SX2c', 'M', '.', 'L', 'SX2d')
    t('SX2d', '1', '.', 'L', 'SX2d')
    t('SX2d', 'M', '.', 'R', 'SX2e')
    t('SX2e', '1', '0', 'R', BEEP)
    t(BEEP, '1', '.', 'R', 'CG1')
    # compare L (first block after the gap) with R (the last)
    t('CG1', '01M', '.', 'R', 'CG1')
    t('CG1', 'B', '.', 'R', 'CG2')
    t('CG2', 'B', '.', 'R', 'CG2')
    t('CG2', '1', '0', 'R', 'CR1')
    t('CL1', '0', '.', 'R', 'CL1')
    t('CL1', '1', '0', 'R', 'CR1')
    t('CL1', 'M', '.', 'R', 'UR1')             # L <= R: unmark, multiply again
    t('CR1', '1', '.', 'R', 'CR1')
    t('CR1', 'M', '.', 'R', 'CR2')
    t('CR2', 'B0', '.', 'R', 'CR2')
    t('CR2', '1', '0', 'L', 'CB1')
    t('CR2', 'M', '.', 'L', BOOP)              # L > R: output
    t('CB1', 'B0', '.', 'L', 'CB1')
    t('CB1', 'M', '.', 'L', 'CB2')
    t('CB2', '1', '.', 'L', 'CB2')
    t('CB2', '0', '.', 'R', 'CL1')
    t('UR1', 'B1', '.', 'R', 'UR1')
    t('UR1', '0', '1', 'R', 'UR1')
    t('UR1', 'M', '.', 'L', 'UR2')
    t('UR2', '1B', '.', 'L', 'UR2')
    t('UR2', 'M', '.', 'L', 'UR3')
    t('UR3', '1', '.', 'L', 'UR3')
    t('UR3', '0', '1', 'L', 'UR3')
    t('UR3', 'B', '.', 'L', 'UR4')
    t('UR4', '1MB', '.', 'L', 'UR4')
    t('UR4', '0', '.', 'R', 'MA')
    t(BOOP, '01', '.', 'R', 'CLN1')
    t('CLN1', 'M', 'B', 'L', 'CLN2')           # erase W leftwards, stop at ET
    t('CLN2', '01B', 'B', 'L', 'CLN2')
    t('CLN2', 'M', 'B', 'L', 'CLN3')
    t('CLN3', '01B', 'B', 'L', 'CLN3')
    t('CLN3', 'M', 'B', 'L', 'CLN4')
    t('CLN4', '01', 'B', 'L', 'CLN4')
    t('CLN4', 'M', 'B', 'L', 'CLN5')
    t('CLN5', '01', 'B', 'L', 'CLN5')
    t('CLN5', 'M', '.', 'L', 'N2')
    # ---- next composition --------------------------------------------------------------------
    t('NX0', 'B', '.', 'L', 'NX0')
    t('NX0', 'M', '.', 'L', 'N2')
    t('N2', '1', '.', 'L', 'N3')
    t('N3', '1', '.', 'L', 'N4')               # b >= 2: a += 1, b -= 1
    t('N3', 'M', '1', 'L', 'NW2')              # b == 1: (1, c), c one larger
    t('N4', '1', '.', 'L', 'N4')
    t('N4', 'M', '1', 'R', 'N5')
    t('N5', '1', 'M', 'R', 'N6')
    t('N6', '1', '.', 'R', 'N6')
    t('N6', 'M', '.', 'L', 'A0')
    t('NW2', '1', '.', 'L', 'NW2')
    t('NW2', 'M', '.', 'R', 'NW3')
    t('NW3', '1', '.', 'R', 'NW4')
    t('NW4', '1', 'M', 'R', 'NW5')
    t('NW5', '1', '.', 'R', 'NW5')
    t('NW5', 'M', '1', 'R', 'NW6')
    t('NW6', 'B', 'M', 'L', 'A0')
    g.beep = BEEP
    return g


def states(g):
    return {q for q, _ in g.d}
