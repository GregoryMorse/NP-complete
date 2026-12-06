"""Erdős–Moser (BB): a 4-symbol logical machine that halts iff 1^k + 2^k + ... + (m-1)^k = m^k for
some m and some k >= 2 (the conjecture: the only solution of the equation is 1 + 2 = 3, k = 1).

For each m it keeps the list of pairs (i, i^k), i = 1..m, and raises k until the sum S of the
powers of 1..m-1 drops to (halt if S == m^k) or below P = m^k: S/P = sum (i/m)^k decreases
strictly in k, so for every m the loop ends.

Tape (blank elsewhere; the list drifts right, every pass rebuilding it beyond its end):

    b_1 M p_1 M b_2 M p_2 M ... b_m M p_m M M        (b_i = i, p_i = i^k; an empty block ends it)

  multiply pass   each pair (b, p) -> (b, b*p): b is copied to the end once, then once more per
                  unit of p (that unit erased first); the old pair is erased;
  compare         a unit of p_m (marked from the right) against a unit of p_1..p_(m-1) (found
                  scanning leftwards), until one side runs out;
  reset pass      (S < P: next m) writes (1, 1), then (b+1, b+1) for every old pair (b, p): the
                  list for m + 1 with k = 1; a multiply pass follows, so every m is first
                  compared at k = 2 (and the trivial 1 + 2 = 3 is never seen).

It starts from the list for m = 1, k = 1.
"""
import logic


def erdosmoser(k1=False):
    """k1=True (a test oracle) compares each new m at k = 1 first: it halts at 1 + 2 = 3."""
    g = logic.LTM('I0')
    t = g.t
    for i, s in enumerate('1M1M'):
        t(f'I{i}', 'B', s, 'R', f'I{i + 1}')
    t('I4', 'B', 'M', 'L', 'IL')
    t('IL', '1M', '.', 'L', 'IL')
    t('IL', 'B', '.', 'R', 'MU0')
    # ---- multiply pass ----------------------------------------------------------------------
    t('MU0', 'B', '.', 'R', 'MU0')
    t('MU0', '1', '0', 'R', 'CE')               # copy b ...
    t('MU0', 'M', 'B', 'R', 'ME1')              # the old list's end
    t('CB', '0', '.', 'R', 'CB')
    t('CB', '1', '0', 'R', 'CE')
    t('CB', 'M', '.', 'R', 'CBM')
    t('CE', '01M', '.', 'R', 'CE')
    t('CE', 'B', '1', 'L', 'CR')
    t('CR', '1M', '.', 'L', 'CR')
    t('CR', '0', '.', 'R', 'CB')
    t('CBM', '1M', '.', 'R', 'CBM')
    t('CBM', 'B', 'M', 'L', 'CR2')              # ... and close it
    t('CR2', '1M', '.', 'L', 'CR2')
    t('CR2', '0', '1', 'L', 'UB')
    t('UB', '0', '1', 'L', 'UB')
    t('UB', 'B', '.', 'R', 'PB')
    t('PB', '1', '.', 'R', 'PB')
    t('PB', 'M', '.', 'R', 'PU')
    t('PU', 'B', '.', 'R', 'PU')
    t('PU', '1', 'B', 'L', 'GB')                # a unit of p: one more copy of b
    t('PU', 'M', '.', 'R', 'PE1')               # p used up
    t('GB', 'B', '.', 'L', 'GB')
    t('GB', 'M', '.', 'L', 'GB2')
    t('GB2', '1', '.', 'L', 'GB2')
    t('GB2', 'B', '.', 'R', 'CB2')
    t('CB2', '0', '.', 'R', 'CB2')
    t('CB2', '1', '0', 'R', 'CE2')
    t('CB2', 'M', '.', 'L', 'UB')
    t('CE2', '01', '.', 'R', 'CE2')
    t('CE2', 'M', '.', 'R', 'CE3')
    t('CE3', 'B1', '.', 'R', 'CE3')
    t('CE3', 'M', '.', 'R', 'CE4')
    t('CE4', '1M', '.', 'R', 'CE4')
    t('CE4', 'B', '1', 'L', 'CR3')
    t('CR3', '1MB', '.', 'L', 'CR3')
    t('CR3', '0', '.', 'R', 'CB2')
    t('PE1', '1M', '.', 'R', 'PE1')
    t('PE1', 'B', 'M', 'L', 'PE2')              # close the product
    t('PE2', '1M', '.', 'L', 'PE2')
    t('PE2', 'B', '.', 'R', 'PE3')
    t('PE3', 'M', 'B', 'L', 'PE4')              # erase the old pair
    t('PE4', 'B', '.', 'L', 'PE4')
    t('PE4', 'M', 'B', 'L', 'PE5')
    t('PE5', '1', 'B', 'L', 'PE5')
    t('PE5', 'B', '.', 'R', 'MU0')
    t('ME1', '1M', '.', 'R', 'ME1')
    t('ME1', 'B', 'M', 'L', 'C0')               # the new list's end
    # ---- compare S = p_1 + ... + p_(m-1) with P = p_m ------------------------------------------
    t('C0', 'M', '.', 'L', 'CP')
    t('CP', '0', '.', 'L', 'CP')
    t('CP', '1', '0', 'L', 'SK1')
    t('CP', 'M', '.', 'L', 'PX')                # P used up
    t('SK1', '01', '.', 'L', 'SK1')
    t('SK1', 'M', '.', 'L', 'SK2')
    t('SK2', '1', '.', 'L', 'SK2')
    t('SK2', 'M', '.', 'L', 'SPa')
    t('SK2', 'B', '.', 'R', 'LS1')              # m = 1: S = 0
    t('SPa', '0', '.', 'L', 'SPa')
    t('SPa', '1', '0', 'R', 'BACK')
    t('SPa', 'M', '.', 'L', 'SPb')
    t('SPb', '1', '.', 'L', 'SPb')
    t('SPb', 'M', '.', 'L', 'SPa')
    t('SPb', 'B', '.', 'R', 'LS1')              # S used up first: S < P
    t('BACK', '01M', '.', 'R', 'BACK')
    t('BACK', 'B', '.', 'L', 'BK2')
    t('BK2', 'M', '.', 'L', 'C0')
    t('PX', '1', '.', 'L', 'PX')
    t('PX', 'M', '.', 'L', 'SQa')
    t('SQa', '0', '.', 'L', 'SQa')
    t('SQa', '1', '.', 'R', 'GR1')              # S > P: multiply again
    t('SQa', 'M', '.', 'L', 'SQb')
    t('SQb', '1', '.', 'L', 'SQb')
    t('SQb', 'M', '.', 'L', 'SQa')
    # (SQb, B): S == P -> HALT
    for p, nx in (('GR', 'MU0'), ('LS', 'RSa')):
        t(p + '1', '01M', '.', 'R', p + '1')
        t(p + '1', 'B', '.', 'L', p + '2')
        t(p + '2', '0', '1', 'L', p + '2')
        t(p + '2', '1M', '.', 'L', p + '2')
        t(p + '2', 'B', '.', 'R', nx)
    # ---- reset pass: (1,1), then (b+1, b+1) for each pair ---------------------------------------
    t('RSa', '1M', '.', 'R', 'RSa')
    t('RSa', 'B', '1', 'R', 'RSb')
    t('RSb', 'B', 'M', 'R', 'RSc')
    t('RSc', 'B', '1', 'R', 'RSd')
    t('RSd', 'B', 'M', 'L', 'RSe')
    t('RSe', '1M', '.', 'L', 'RSe')
    t('RSe', 'B', '.', 'R', 'RS0')
    t('RS0', 'B', '.', 'R', 'RS0')
    t('RS0', '1', '0', 'R', 'RE')
    t('RS0', 'M', 'B', 'R', 'RN1')              # the old list's end
    t('RB', '0', '.', 'R', 'RB')
    t('RB', '1', '0', 'R', 'RE')
    t('RB', 'M', '.', 'R', 'RM')
    t('RE', '01M', '.', 'R', 'RE')
    t('RE', 'B', '1', 'L', 'RL')
    t('RL', '1M', '.', 'L', 'RL')
    t('RL', '0', '.', 'R', 'RB')
    t('RM', '1M', '.', 'R', 'RM')
    t('RM', 'B', '1', 'R', 'RM2')               # copy 1 + 1, closed
    t('RM2', 'B', 'M', 'L', 'RL0')
    t('RL0', '1M', '.', 'L', 'RL0')
    t('RL0', '0', 'B', 'L', 'R2c')              # copy 2 erases b from the right
    t('R2c', '0', '.', 'R', 'RA')
    t('R2c', 'B', '.', 'R', 'RAL')
    t('RA', '0B', '.', 'R', 'RA')
    t('RA', 'M', '.', 'R', 'RA2')
    t('RA2', '1M', '.', 'R', 'RA2')
    t('RA2', 'B', '1', 'L', 'RL2')
    t('RL2', '1MB', '.', 'L', 'RL2')
    t('RL2', '0', 'B', 'L', 'R2c')
    t('RAL', 'B', '.', 'R', 'RAL')
    t('RAL', 'M', '.', 'R', 'RAL2')
    t('RAL2', '1M', '.', 'R', 'RAL2')
    t('RAL2', 'B', '1', 'R', 'RAL3')
    t('RAL3', 'B', '1', 'R', 'RAL3b')           # the + 1
    t('RAL3b', 'B', 'M', 'L', 'RAL4')
    t('RAL4', '1M', '.', 'L', 'RAL4')
    t('RAL4', 'B', '.', 'R', 'RAL5')
    t('RAL5', 'M', 'B', 'R', 'RP')              # erase b's terminator and p
    t('RP', '1', 'B', 'R', 'RP')
    t('RP', 'M', 'B', 'R', 'RS0')
    t('RN1', '1M', '.', 'R', 'RN1')
    t('RN1', 'B', 'M', 'L', 'C0' if k1 else 'RN2')
    t('RN2', '1M', '.', 'L', 'RN2')
    t('RN2', 'B', '.', 'R', 'MU0')
    g.states()
    return g, {('SQb', 'B')}


def lists(maxm):
    """Reference: for m = 1..maxm, the (S, P) pairs compared, k = 2, 3, ... until S <= P."""
    out = []
    for m in range(1, maxm + 1):
        k = 2
        while True:
            S, P = sum(i ** k for i in range(1, m)), m ** k
            out.append((m, k, S, P))
            if S <= P:
                break
            k += 1
    return out
