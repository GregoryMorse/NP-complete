"""Beal (BB): a 4-symbol logical machine that halts iff A^x + B^y = C^z for some positive A, B, C
with gcd(A, B) = 1 and x, y, z >= 3 (the conjecture: none).

For coprime-free sums gcd(A, B) = 1 <=> gcd(P, Q) = 1 for P = A^x, Q = B^y.  A = 1 or B = 1 is
left out: 1 + B^y = C^z has no solution with y, z >= 3 (Mihailescu), so nothing is lost.

For N = 2, 3, ...: if N is a power (c^k, c >= 2, k >= 3), every earlier power P is tried with
Q = N - P: Q a power and gcd(P, Q) = 1 -> HALT.  Then N joins the list of powers.

Tape (blank elsewhere):

    N M  L_1 M L_2 M ... L_r M  M  work          (N grows leftwards; L = the powers found)

  is_power(w)   w is the last block before the area  f M c M p  (f = two flag cells: "a
                multiply done", "a compare done"): c = 2, 3, ...; p = c, then p := p c
                (each original unit of p gets c - 1 new ones) twice, then compare p with w
                after every further multiply: = -> TRUE; < -> multiply; > -> FALSE if it was
                c^3 (no larger c can work), else c + 1.  It is called on a copy w of N, or on
                Q = N - P (after a copy P' of P): the cell left of w's left M tells which;
  pairs         the L blocks are used up left to right (marked 0 as they are copied to P');
                Q = copy of N minus |P'| units from its right end; when L is used up, the copy
                w of N, which stays in front of the work area, becomes L's new last block;
  gcd(P', Q)    subtractive Euclid in place: a unit of P' against a unit of Q; the larger loses
                its matched prefix (turned into M's, so no gaps), until both run out together;
                gcd = 1 iff P' then has a single unit.
"""
import logic


def beal(no_gcd=False):
    """no_gcd=True (a test oracle) halts at the first sum of two powers that is a power, coprime
    or not: 2^3 + 2^3 = 2^4."""
    g = logic.LTM('I0')
    t = g.t
    t('I0', 'B', '1', 'R', 'I1')                  # N = 1, L empty
    t('I1', 'B', 'M', 'R', 'I2')
    t('I2', 'B', 'M', 'L', 'MA')
    # ---- N += 1 (also: the L marks are undone on the way) and copy N to the work area ----------
    t('MA', '0', '1', 'L', 'MA')
    t('MA', '1M', '.', 'L', 'MA')
    t('MA', 'B', '1', 'L', 'CNa')
    t('CNa', '01M', '.', 'L', 'CNa')
    t('CNa', 'B', '.', 'R', 'CNb')
    t('CNb', '0', '.', 'R', 'CNb')
    t('CNb', '1', '0', 'R', 'CNc')
    t('CNb', 'M', '.', 'L', 'CNd')
    t('CNc', '01M', '.', 'R', 'CNc')
    t('CNc', 'B', '1', 'L', 'CNa')
    t('CNd', '0', '1', 'L', 'CNd')
    t('CNd', 'B', '.', 'R', 'CNe')
    t('CNe', '01M', '.', 'R', 'CNe')
    t('CNe', 'B', 'M', 'L', 'CNf')
    t('CNf', '1', '.', 'L', 'CNf')
    t('CNf', 'M', '.', 'L', 'CNg')
    t('CNg', 'M', '.', 'R', 'AI0')                # w = N: is_power(N)
    t('CNg', '1', '.', 'L', 'KP')                 # after P': Q = N - P
    # ---- Q -= |P'| ------------------------------------------------------------------------------
    t('KP', '1', '.', 'L', 'KP')
    t('KP', '0M', '.', 'R', 'KU')
    t('KU', '1', '0', 'R', 'KR')
    t('KU', 'M', '.', 'L', 'KV')
    t('KR', '01M', '.', 'R', 'KR')
    t('KR', 'B', '.', 'L', 'KR2')
    t('KR2', 'M', 'B', 'L', 'KR3')
    t('KR3', '1', 'M', 'L', 'KQ')
    t('KQ', '1', '.', 'L', 'KQ')
    t('KQ', 'M', '.', 'L', 'KP')
    t('KV', '0', '1', 'L', 'KV')
    t('KV', 'M', '.', 'R', 'AI0')                 # is_power(Q)
    # ---- is_power(w): the area f M c M p, c = 1 ------------------------------------------------
    t('AI0', '01M', '.', 'R', 'AI0')
    t('AI0', 'B', '0', 'R', 'AI2')
    t('AI2', 'B', '0', 'R', 'AI3')
    t('AI3', 'B', 'M', 'R', 'AI4')
    t('AI4', 'B', '1', 'R', 'AI5')
    t('AI5', 'B', 'M', 'R', 'NC1')
    # next c: p erased, c += 1, p := c, f := 00
    t('NC1', '01M', '.', 'R', 'NC1')
    t('NC1', 'B', '.', 'L', 'NC2')
    t('NC2', '01', 'B', 'L', 'NC2')
    t('NC2', 'M', '1', 'R', 'NC3')
    t('NC3', 'B', 'M', 'L', 'CP2')
    t('CP1', '1', '.', 'L', 'CP1')
    t('CP1', 'M', '.', 'L', 'CP2')
    t('CP2', '1', '.', 'L', 'CP2')
    t('CP2', '0M', '.', 'R', 'CP3')
    t('CP3', '1', '0', 'R', 'CP4')
    t('CP3', 'M', '.', 'L', 'CP5')
    t('CP4', '01M', '.', 'R', 'CP4')
    t('CP4', 'B', '1', 'L', 'CP1')
    t('CP5', '0', '1', 'L', 'CP5')
    t('CP5', 'M', '.', 'L', 'CP6')
    t('CP6', '01', '0', 'L', 'CP7')
    t('CP7', '01', '0', 'R', 'MU0')
    # p := p * c
    t('MU0', '01M', '.', 'R', 'MU0')
    t('MU0', 'B', '.', 'L', 'MU1')
    t('MU1', '01', '.', 'L', 'MU1')
    t('MU1', 'M', '.', 'R', 'M1')
    t('M1', '0', '.', 'R', 'M1')
    t('M1', '1', '0', 'L', 'M2')                  # an original unit of p ...
    t('M1', 'B', '.', 'L', 'M7')
    t('M2', '01', '.', 'L', 'M2')
    t('M2', 'M', '.', 'L', 'M3')
    t('M3', '1', '.', 'L', 'M3')
    t('M3', '0M', '.', 'R', 'M4')
    t('M4', '1', '0', 'R', 'M5')                  # ... gets a new unit per unit of c ...
    t('M4', 'M', '.', 'L', 'M6')
    t('M5', '01M', '.', 'R', 'M5')
    t('M5', 'B', '0', 'L', 'M2')
    t('M6', '0', '1', 'L', 'M6')
    t('M6', 'M', '.', 'R', 'M8')
    t('M8', '01M', '.', 'R', 'M8')
    t('M8', 'B', '.', 'L', 'M9')
    t('M9', '0', 'B', 'L', 'M10')                 # ... less one
    t('M10', '01', '.', 'L', 'M10')
    t('M10', 'M', '.', 'R', 'M1')
    t('M7', '0', '1', 'L', 'M7')
    t('M7', 'M', '.', 'L', 'MD1')
    t('MD1', '1', '.', 'L', 'MD1')
    t('MD1', 'M', '.', 'L', 'MD2')
    t('MD2', '01', '.', 'L', 'MD3')
    t('MD3', '0', '1', 'R', 'MU0')                # p was c: multiply again
    t('MD3', '1', '.', 'R', 'CM0')
    # compare p with w
    t('CM0', '01M', '.', 'R', 'CM0')
    t('CM0', 'B', '.', 'L', 'CM1')
    t('CM1', '01', '.', 'L', 'CM1')
    t('CM1', 'M', '.', 'R', 'C1')
    t('C1', '0', '.', 'R', 'C1')
    t('C1', '1', '0', 'L', 'C2')
    t('C1', 'B', '.', 'L', 'C7')                  # p used up
    t('C2', '01', '.', 'L', 'C2')
    t('C2', 'M', '.', 'L', 'C3')
    t('C3', '1', '.', 'L', 'C3')
    t('C3', 'M', '.', 'L', 'C4')
    t('C4', '01', '.', 'L', 'C4')
    t('C4', 'M', '.', 'L', 'C5')
    t('C5', '1', '.', 'L', 'C5')
    t('C5', '0M', '.', 'R', 'C6')
    t('C6', '1', '0', 'R', 'CM0')
    t('C6', 'M', '.', 'L', 'GTw')                 # w used up first: p > w
    t('C7', '01', '.', 'L', 'C7')
    t('C7', 'M', '.', 'L', 'C8')
    t('C8', '1', '.', 'L', 'C8')
    t('C8', 'M', '.', 'L', 'C9')
    t('C9', '01', '.', 'L', 'C9')
    t('C9', 'M', '.', 'L', 'C10')
    t('C10', '1', '.', 'L', 'LTw')                # p < w
    t('C10', '0', '1', 'L', 'EQw')                # p == w
    t('LTw', '01', '1', 'L', 'LTw')
    t('LTw', 'M', '.', 'R', 'LTf')
    t('LTf', '1', '.', 'R', 'LTf')
    t('LTf', 'M', '.', 'R', 'LTf1')
    t('LTf1', '01', '.', 'R', 'LTf2')
    t('LTf2', '01', '1', 'R', 'LTp')
    t('LTp', '01M', '.', 'R', 'LTp')
    t('LTp', 'B', '.', 'L', 'LTp2')
    t('LTp2', '01', '1', 'L', 'LTp2')
    t('LTp2', 'M', '.', 'R', 'M1')
    t('GTw', '0', '1', 'L', 'GTw')
    t('GTw', 'M', '.', 'R', 'GTf')
    t('GTf', '1', '.', 'R', 'GTf')
    t('GTf', 'M', '.', 'R', 'GTf1')
    t('GTf1', '01', '.', 'R', 'GTf2')
    t('GTf2', '1', '.', 'R', 'NC1')               # p > w after a compare: next c
    t('GTf2', '0', '.', 'L', 'FD1')               # c^3 > w: FALSE
    t('EQw', '0', '1', 'L', 'EQw')
    t('EQw', 'M', '.', 'L', 'TD')                 # TRUE
    # ---- results -------------------------------------------------------------------------------
    t('FD1', '01', '.', 'L', 'FD2')
    t('FD2', 'M', '.', 'L', 'FD3')
    t('FD3', '1', '.', 'L', 'FD3')
    t('FD3', 'M', '.', 'L', 'FD4')
    t('FD4', 'M', '.', 'R', 'FA1')                # N is no power: erase, N += 1
    t('FD4', '1', '.', 'L', 'FB1')                # Q is no power: erase, next P
    t('FA1', 'M', '.', 'R', 'FA2')
    t('FA2', '01M', 'B', 'R', 'FA2')
    t('FA2', 'B', '.', 'L', 'FA3')
    t('FA3', 'B', '.', 'L', 'FA3')
    t('FA3', 'M', '.', 'L', 'MA')
    t('FB1', '1', '.', 'L', 'FB1')
    t('FB1', 'M', '.', 'R', 'EW5')
    t('EW5', '01M', 'B', 'R', 'EW5')              # erase the work area after w
    t('EW5', 'B', '.', 'L', 'EW6')
    t('EW6', 'B', '.', 'L', 'EW6')
    t('EW6', 'M', '.', 'L', 'PL0')
    t('TD', 'M', '.', 'R', 'TA1')                 # N is a power: keep w, try the pairs
    t('TA1', 'M', '.', 'R', 'TA2')
    t('TA2', '1', '.', 'R', 'TA2')
    t('TA2', 'M', '.', 'R', 'EW5')
    halts = set()
    if no_gcd:
        halts.add(('TD', '1'))
    else:
        t('TD', '1', '.', 'R', 'TB1')             # Q is a power: drop the area, then gcd
    t('TB1', 'M', '.', 'R', 'TB2')
    t('TB2', '1', '.', 'R', 'TB2')
    t('TB2', 'M', 'B', 'R', 'TB3')
    t('TB3', '01M', 'B', 'R', 'TB3')
    t('TB3', 'B', '.', 'L', 'TB4')
    t('TB4', 'B', '.', 'L', 'TB4')
    t('TB4', '1', '.', 'L', 'G2')
    # ---- pairs: the next unused P in L ----------------------------------------------------------
    t('PL0', '01M', '.', 'L', 'PL0')
    t('PL0', 'B', '.', 'R', 'PL1')
    t('PL1', '1', '.', 'R', 'PL1')
    t('PL1', 'M', '.', 'R', 'PL2')
    t('PL2', '0', '.', 'R', 'PL3')
    t('PL2', '1', '0', 'R', 'PB')                 # copy P to P' (P is used up as it goes)
    t('PL2', 'M', '1', 'R', 'PZ1')                # L used up: w becomes L's last block
    t('PL3', '0', '.', 'R', 'PL3')
    t('PL3', 'M', '.', 'R', 'PL2')
    t('PB', '01M', '.', 'R', 'PB')
    t('PB', 'B', '1', 'L', 'PC')
    t('PC', '1M', '.', 'L', 'PC')
    t('PC', '0', '.', 'R', 'PD')
    t('PD', '1', '0', 'R', 'PB')
    t('PD', 'M', '.', 'R', 'PE')
    t('PE', '01M', '.', 'R', 'PE')
    t('PE', 'B', 'M', 'L', 'CNa')                 # then Q := N, minus P
    t('PZ1', '1', '.', 'R', 'PZ1')
    t('PZ1', 'M', '.', 'L', 'PZ2')
    t('PZ2', '1', 'M', 'L', 'MA')
    # ---- gcd(P', Q): subtractive Euclid ---------------------------------------------------------
    t('G1', '01M', '.', 'R', 'G1')
    t('G1', 'B', '.', 'L', 'G2')
    t('G2', '01', '.', 'L', 'G2')
    t('G2', 'M', '.', 'L', 'G3')
    t('G3', 'M', '.', 'L', 'G3')
    t('G3', '01', '.', 'L', 'G4')
    t('G4', '01', '.', 'L', 'G4')
    t('G4', 'M', '.', 'R', 'G5')
    t('G5', '0', '.', 'R', 'G5')
    t('G5', '1', '0', 'R', 'G6')
    t('G5', 'M', '.', 'R', 'GX')                  # x used up
    t('G6', '01', '.', 'R', 'G6')
    t('G6', 'M', '.', 'R', 'G7')
    t('G7', 'M', '.', 'R', 'G7')
    t('G7', '0', '.', 'R', 'G8')
    t('G7', '1', '0', 'R', 'G1')
    t('G8', '0', '.', 'R', 'G8')
    t('G8', '1', '0', 'R', 'G1')
    t('G8', 'B', '.', 'L', 'GY')                  # y used up: x > y
    t('GX', 'M0', '.', 'R', 'GX')
    t('GX', '1', '.', 'L', 'LT1')                 # x < y
    t('GX', 'B', '.', 'L', 'EQ1')                 # x == y
    t('LT1', '0', 'M', 'L', 'LT1')                # y loses its matched prefix
    t('LT1', 'M', '.', 'L', 'LT2')
    t('LT2', 'M', '.', 'L', 'LT2')
    t('LT2', '0', '1', 'L', 'LT3')
    t('LT3', '0', '1', 'L', 'LT3')
    t('LT3', 'M', '.', 'R', 'G5')
    t('GY', '0', '1', 'L', 'GY')
    t('GY', 'M', '.', 'L', 'GY2')
    t('GY2', 'M', '.', 'L', 'GY2')
    t('GY2', '1', '.', 'L', 'GY3')
    t('GY2', '0', '1', 'L', 'GY4')                # x's last mark had no partner: undo it
    t('GY3', '1', '.', 'L', 'GY3')
    t('GY3', '0', '1', 'L', 'GY4')
    t('GY4', '0', 'M', 'L', 'GY4')                # x loses its matched prefix
    t('GY4', 'M', '.', 'R', 'G1')
    t('EQ1', '0', '.', 'L', 'EQ1')
    t('EQ1', 'M', '.', 'L', 'EQ2')
    t('EQ2', 'M', '.', 'L', 'EQ2')
    t('EQ2', '0', '.', 'L', 'EQ3')
    if not no_gcd:
        halts.add(('EQ3', 'M'))                   # gcd 1: a counterexample
    t('EQ3', '0', '.', 'L', 'EQc')
    t('EQc', '0M', '.', 'L', 'EQc')
    t('EQc', '1', '.', 'R', 'EQd')
    t('EQd', 'M', '.', 'R', 'EW5')
    g.states()
    return g, halts


def is_power(n):
    return any(c ** k == n for c in range(2, n + 1) if c ** 3 <= n for k in range(3, n.bit_length() + 1))


def events(maxn, no_gcd=False):
    """Reference: the (N, P) pairs whose Q = N - P is tested, for the powers N <= maxn, and
    the first (N, P) that halts."""
    out, L = [], []
    for N in range(2, maxn + 1):
        if not is_power(N):
            continue
        for P in L:
            out.append((N, P))
            Q = N - P
            if is_power(Q) and (no_gcd or __import__('math').gcd(P, Q) == 1):
                return out, (N, P)
        L.append(N)
    return out, None
