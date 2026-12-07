#!/usr/bin/env python3
"""Generate formal/ZP/Cryptid/ABCSeg.lean: the segment lemmas of the abc logical machine
(`abcLogic`, formal/ZP/Cryptid/LogicABC.lean); ZP/Cryptid/ABC.lean puts them together.  Every segment
is proved twice, for `abcLogic` (no beep inside) and for `abcLogicB` (no boop inside), and the two
are combined into `R2`.  Tape `M 1^a M 1^b M` (`cryptids/abcrad.py`), then the work area."""
import segkit as K
from segkit import cnt, wrd

K.init('ABC', 'abc')

X, Y, R = wrd('X', 'S0123'), wrd('Y', 'S13'), wrd('R', 'S0123')
a, b, c, i, j, k, m, n, p, q, r, s, t, u, v = (cnt(x) for x in 'abcijkmnpqrstuv')
SEGS = []


def S(name, doc, vs, q0, L, Rr, dl, q2, L2, R2, dl2):
    SEGS.append((name, vs))
    K.S(name, doc, vs, q0, L, Rr, dl, q2, L2, R2, dl2)


def gen():
    # ---- copy a and b into the work area ---------------------------------------------------------
    S('cpA', 'Copy a unit of `a`.', [i, k, Y, j],
      'CA', '', 'M i>0 1 k>1 M Y M j>1', False, 'CA', '', 'M i>0 0 k>1 M Y M j>1 1', False)
    S('cpB0', 'Copy the first unit of `b`.', [i, k, j],
      'CA', '', 'M i>0 M 1 k>1 M j>1', False, 'CA', '', 'M i>0 M 0 k>1 M j>1 M 1', False)
    S('cpB', 'Copy a further unit of `b`.', [i, m, k, j, n],
      'CA', '', 'M i>0 M 0 m>0 1 k>1 M j>1 M 1 n>1', False,
      'CA', '', 'M i>0 M 0 m>0 0 k>1 M j>1 M 1 n>1 1', False)
    S('cpEnd', 'Both copied: to the work area.', [i, m],
      'CA', '', 'M i>0 M 0 m>0 M i>1 M 1 m>1', False,
      'EUu', 'M i>1 M 1 m>1 M', 'i>1 M 1 m>1 M', False)
    # ---- subtractive Euclid on u M v M -------------------------------------------------------------
    S('euP', 'A unit of `u` paired with one of `v`.', [X, p, m, r, q, n, s],
      'EUu', 'X M', 'p>B m>0 1 r>1 M q>B n>0 1 s>1 M', False,
      'EUu', 'X M', 'p>B m>0 0 r>1 M q>B n>0 0 s>1 M', False)
    S('euU', '`u` used up: `v := v - u`.', [X, p, m, q, n, s],
      'EUu', 'X M', 'p>B m>0 M q>B n>0 1 s>1 M', False,
      'EUu', 'X M', 'p>B m>1 M q>B n>B 1 s>1 M', False)
    S('euV', '`v` used up: `u := u - v`.', [X, p, m, r, q, n],
      'EUu', 'X M', 'p>B m>0 1 r>1 M q>B n>0 M', False,
      'EUu', 'X M', 'p>B m>B 1 r>1 M q>B n>1 M', False)
    S('euOne', '`u = v = 1`: coprime, the work area erased.', [X, q],
      'EUu', 'X M', '0 M q>B 0 M', False, 'XE0', 'X M B B q>B B', 'B', True)
    S('euOne1', '`u = v = 1`: coprime, the work area erased.', [X, p, q],
      'EUu', 'X M', 'B p>B 0 M q>B 0 M', False, 'XE0', 'X M B p>B B B q>B B', 'B', True)
    S('euMore', '`u = v ≥ 2`: not coprime, the work area erased.', [X, p, m, q, n],
      'EUu', 'X M', 'p>B 0 0 m>0 M q>B n>0 M', False, 'NX0', 'X M p>B B B m>B B q>B n>B', 'B', True)

    # ---- back to the left wall --------------------------------------------------------------------
    S('xeBack', 'Back to the left wall.', [Y, t],
      'XE0', 'Y M B t>B', '', True, 'CC', '', 'Y M B t>B', False)
    # ---- c := a + b -------------------------------------------------------------------------------
    S('ccA', 'A unit of `a` added to `c`.', [i, k, Y, j],
      'CC', '', 'M i>0 1 k>1 M Y M j>1', False, 'CC', '', 'M i>0 0 k>1 M Y M j>1 1', False)
    S('ccB', 'A unit of `b` added to `c`.', [i, m, k, j],
      'CC', '', 'M i>0 M m>0 1 k>1 M j>1', False, 'CC', '', 'M i>0 M m>0 0 k>1 M j>1 1', False)
    S('ccEnd', '`c` done.', [i, m, j],
      'CC', '', 'M i>0 M m>0 M j>1', False, 'XO0', '', 'M i>1 M m>1 M j>1 M', False)
    # ---- x := a b c -------------------------------------------------------------------------------
    Z, P, C = wrd('Z', 'S0123'), wrd('P', 'S23'), wrd('C', 'S13')
    S('xIc', 'A unit of `c`: a unit appended to `x`.', [Z, i, k, j],
      'XIc', 'Z i>0', '1 k>1 M j>1', False, 'XIc', 'Z i>0 0', 'k>1 M j>1 1', False)
    S('xIcEnd', '`c` done: the next unit of `b`.', [Y, P, i, j],
      'XIc', 'Y M P M i>0', 'M j>1', False, 'XMb', 'Y M', 'P M i>1 M j>1', False)
    S('xMb', 'A unit of `b`: through `c`.', [Y, i, k, C, j],
      'XMb', 'Y M', 'i>0 1 k>1 M C M j>1', False, 'XIc', 'Y M i>0 0 k>1 M', 'C M j>1', False)
    S('xMbEnd', '`b` done: the next unit of `a`.', [P, i, R],
      'XMb', 'M P M', 'i>0 M R', False, 'XOa', 'M', 'P M i>1 M R', False)
    S('xOa', 'A unit of `a`: through `b`.', [i, k, R],
      'XOa', 'M', 'i>0 1 k>1 M R', False, 'XMb', 'M i>0 0 k>1 M', 'R', False)
    S('xEnd', '`x` done: `d = d\' = 1`, the first radical pass.', [i, Y],
      'XOa', 'M i>0', 'M Y', False, 'INC1', 'M i>1 M Y M 0', 'M 0 M', True)
    # ---- the radical: one pass of `x` against the trial divisor `d` -----------------------------
    W, V, Q2 = wrd('W', 'S0123'), wrd('V', 'S0123'), wrd('Q', 'S0123')
    g, h, d, e = cnt('g'), cnt('h'), cnt('d'), cnt('e')
    S('sfGo', 'The next unit of `x`: to `d`.', [Z, u, R],
      'SF', 'Z', '1 u>1 M R', False, 'SGp', 'Z 1 u>1 M', 'R', False)
    S('sgDel0', 'Hole at 0 advanced: the unit is deleted.', [W, g, r, R],
      'SGp', 'W', 'g>B 0 1 r>1 M R', False, 'RD2', 'W g>B 1', '0 r>1 M R', True)
    S('sgDelH', 'Hole advanced: the unit is deleted.', [W, g, h, r, R],
      'SGp', 'W', 'g>B 1 h>1 0 1 r>1 M R', False, 'RD2', 'W g>B 1', 'h>1 1 0 r>1 M R', True)
    S('sgKeep0', 'Hole wraps (`d = 1`): the unit is kept.', [W, g, R],
      'SGp', 'W', 'g>B 0 M R', False, 'SW', 'W g>B 1', 'M R', True)
    S('sgKeepH', 'Hole wraps: the unit is kept.', [W, g, h, R],
      'SGp', 'W', 'g>B 1 h>1 0 M R', False, 'SW', 'W g>B 1', 'h>1 1 M R', True)
    S('rdGap', 'Back over the gap.', [V, g, R],
      'RD2', 'V M B g>B 1', 'R', True, 'RD4', 'V', 'M B g>B 1 R', True)
    S('rdNoGap', 'Back to `x`.', [V, R], 'RD2', 'V M 1', 'R', True, 'RD4', 'V', 'M 1 R', True)
    for w, wn in (('M', 'M'), ('B', 'B'), ('0', 'K')):
        S('rd' + wn, 'The unit deleted.', [X, u, R],
          'RD4', 'X %s 1 u>1' % w, 'R', True, 'SF', 'X %s B' % w, 'u>1 R', False)
        S('rk' + wn, 'The unit kept.', [X, u, R],
          'RK4', 'X %s 1 u>1' % w, 'R', True, 'SF', 'X %s 0' % w, 'u>1 R', False)
    S('swGap', 'Hole of `d` to 0: to `d\'`.', [V, g, k, R],
      'SW', 'V M B g>B 1', 'k>1 M R', True, 'SDH', 'V M B g>B 0 k>1 M', 'R', False)
    S('swNoGap', 'Hole of `d` to 0: to `d\'`.', [V, k, R],
      'SW', 'V M 1', 'k>1 M R', True, 'SDH', 'V M 0 k>1 M', 'R', False)
    S('eAdv0', 'Hole of `d\'` advanced.', [Q2, r, R],
      'SDH', 'Q M', '0 1 r>1 M R', False, 'RK2', 'Q', 'M 1 0 r>1 M R', True)
    S('eAdvH', 'Hole of `d\'` advanced.', [Q2, h, r, R],
      'SDH', 'Q M', '1 h>1 0 1 r>1 M R', False, 'RK2', 'Q', 'M 1 h>1 1 0 r>1 M R', True)
    S('eWrap0', 'Hole of `d\'` wraps (`d = 1`).', [Q2, R],
      'SDH', 'Q M', '0 M R', False, 'RK2', 'Q', 'M 0 M R', True)
    S('eWrapH', 'Hole of `d\'` wraps.', [Q2, h, R],
      'SDH', 'Q M', '1 h>1 0 M R', False, 'RK2', 'Q', 'M 0 h>1 1 M R', True)
    S('rkGap', 'Back over the gap.', [V, g, k, R],
      'RK2', 'V M B g>B 0 k>1', 'R', True, 'RK4', 'V', 'M B g>B 0 k>1 R', True)
    S('rkNoGap', 'Back to `x`.', [V, k, R],
      'RK2', 'V M 0 k>1', 'R', True, 'RK4', 'V', 'M 0 k>1 R', True)
    # ---- the pass done --------------------------------------------------------------------------
    S('seSq', '`d | x` and `d | q`: `x := q`.', [Z, g, k, r],
      'SF', 'Z', 'M g>B 0 k>1 M 0 r>1 M', False, 'SU2', 'Z M g>B 0', 'k>1 M 0 r>1 M', True)
    S('seNq', '`d | x` but not `d | q`: `x` restored.', [Z, g, k, h, r],
      'SF', 'Z', 'M g>B 0 k>1 M 1 h>1 0 r>1 M', False, 'FD2', 'Z M g>B 0', 'k>1 M 1 h>1 0 r>1 M', True)
    S('seNGap', '`d` does not divide `x`: `x` restored.', [Z, g, R],
      'SF', 'Z', 'M B g>B 1 R', False, 'FR0', 'Z', 'M B g>B 1 R', True)
    S('seNNoGap', '`d` does not divide `x`: `x` restored.', [Z, R],
      'SF', 'Z', 'M 1 R', False, 'FR0', 'Z', 'M 1 R', True)
    for st, nx in (('SU2', 'SU4'), ('FD2', 'FR0')):
        S(st.lower() + 'Gap', 'Back over the gap.', [V, g, R],
          st, 'V M B g>B 0', 'R', True, nx, 'V', 'M B g>B 0 R', True)
        S(st.lower() + 'NoGap', 'Back to `x`.', [V, R], st, 'V M 0', 'R', True, nx, 'V', 'M 0 R', True)
    S('su4Blk', 'A kept unit restored.', [X, n, R], 'SU4', 'X n>B 0', 'R', True, 'SU4', 'X', 'n>B 1 R', True)
    S('su4End', 'To the start of `x`.', [X, R], 'SU4', 'X M', 'R', True, 'SU5', 'X M', 'R', False)
    S('su5Blk', 'Over a block.', [X, n, R], 'SU5', 'X', 'n>B 1 R', False, 'SU5', 'X n>B 1', 'R', False)
    S('su5End', 'To the end of `x`.', [X, R], 'SU5', 'X', 'M R', False, 'CP2', 'X', 'M R', True)
    # compaction: the last unit to the first hole; trailing holes absorbed by the terminator
    S('cpAbs', 'A trailing hole absorbed.', [X, R], 'CP2', 'X B', 'M R', True, 'CP2', 'X', 'M B R', True)
    S('cpLast', 'A unit last.', [X, R], 'CP2', 'X 1', 'M R', True, 'CP4', 'X', '1 M R', True)
    S('cp4One', 'Back.', [X, R], 'CP4', 'X 1', 'R', True, 'CP4', 'X', '1 R', True)
    S('cp4B', 'Back.', [X, R], 'CP4', 'X B', 'R', True, 'CP4', 'X', 'B R', True)
    S('cp4End', 'At the start.', [X, R], 'CP4', 'X M', 'R', True, 'CP5', 'X M', 'R', False)
    S('cp5One', 'Over a unit.', [X, R], 'CP5', 'X', '1 R', False, 'CP5', 'X 1', 'R', False)
    S('cp5Fill', 'The first hole filled.', [X, R], 'CP5', 'X', 'B R', False, 'CP6', 'X 1', 'R', False)
    S('cp5Done', 'No hole: the next pass.', [X, R], 'CP5', 'X', 'M R', False, 'SFL', 'X', 'M R', True)
    S('cp6One', 'On.', [X, R], 'CP6', 'X', '1 R', False, 'CP6', 'X 1', 'R', False)
    S('cp6B', 'On.', [X, R], 'CP6', 'X', 'B R', False, 'CP6', 'X B', 'R', False)
    S('cp6End', 'The last unit removed.', [X, R], 'CP6', 'X 1', 'M R', False, 'CP2', 'X B', 'M R', True)
    S('sfl', 'To the start of `x`.', [X, u, R], 'SFL', 'X M 1 u>1', 'R', True, 'SF', 'X M', '1 u>1 R', False)
    # restore x
    S('fr0Kept', 'Trailing deleted units restored, a kept unit found.', [X, n, R],
      'FR0', 'X 0 n>B', 'R', True, 'FR1', 'X', '1 n>1 R', True)
    S('fr0None', 'No unit kept: `d > x`, the radical done.', [X, n, R],
      'FR0', 'X M n>B', 'R', True, 'TM1', 'X M', 'n>1 R', False)
    S('fr1Blk', 'A block restored.', [X, n, R], 'FR1', 'X n>B 0', 'R', True, 'FR1', 'X', 'n>1 1 R', True)
    S('fr1End', '`x` restored: `d := d + 1`.', [X, u, R],
      'FR1', 'X M', '1 u>1 M R', True, 'INC1', 'X M 1 u>1 M', 'R', False)
    # d := d + 1, d' := d' + 1, holes at 0
    P2, Q3 = wrd('P', 'S23'), wrd('Q', 'S23')
    for sy in '01':
        for sy2 in '01':
            S('inc%s%s' % (sy, sy2), '`d` and `d\'` one longer.', [W, g, P2, R],
              'INC1', 'W', 'g>B %s P M %s R' % (sy, sy2), False, 'IN4', 'W g>B 0 P>1 1 M', 'R', False)
    for sy in '01':
        S('in4' + sy, '`d\'` one longer.', [W, Q3],
          'IN4', 'W', '%s Q M' % sy, False, 'IB1', 'W 0 Q>1 1 1', 'M', True)
    S('in4One', '`d\'` one longer (`d = 1`).', [W], 'IN4', 'W', 'M', False, 'IB1', 'W 0 1', 'M', True)
    S('ibGap', 'Back to the start of `x`.', [V, g, k, m, R],
      'IB1', 'V M B g>B 0 k>1 M 0 m>1', 'M R', True, 'SFL', 'V', 'M B g>B 0 k>1 M 0 m>1 M R', True)
    S('ibNoGap', 'Back to the start of `x`.', [V, k, m, R],
      'IB1', 'V M 0 k>1 M 0 m>1', 'M R', True, 'SFL', 'V', 'M 0 k>1 M 0 m>1 M R', True)
    # ---- the radical done: `d`, `d'` become `L = R = 1` --------------------------------------
    l = cnt('l')
    for y in '01':
        for z in '01':
            S('tmD' + y + z, '`d` erased to `L = 1`.', [X, r, g, P2, R],
              'TM1', 'X M', 'r>1 M g>B %s P %s M R' % (y, z), False,
              'TM5', 'X M r>1 M g>B B P>B 1', 'M R', False)
            S('tmE' + y + z, '`d\'` erased to `R = 1`: pair `r` with `c`.', [X, r, g, P2],
              'TM5', 'X M r>1 M B g>B 1', 'M %s P %s M' % (y, z), False,
              'PR', 'X M r>1', 'M B g>B 1 M B P>B 1 M', True)
    # ---- c against r -------------------------------------------------------------------------
    S('prPair', 'A unit of `r` paired with one of `c`.', [X, i, j, m, k, R],
      'PR', 'X M i>1 1 j>0 M m>1 1', 'k>0 M R', True, 'PR', 'X M i>1 0 j>0 M m>1', '0 k>0 M R', True)
    S('prCExh', '`c` used up first: `c < r`.', [X, j, m, k, R],
      'PR', 'X M j>0 M m>1 1', 'k>0 M R', True, 'SK2', 'X M', 'j>0 M m>1 0 k>0 M R', False)
    S('prEq', '`r` used up with `c`: `c = r`.', [X, j, k, R],
      'PR', 'X M j>0 M', 'k>0 M R', True, 'SK2', 'X M', 'j>0 M k>0 M R', False)
    S('prGt', '`c > r`: to the power loop, the cursor at `r[0]`.', [X, i, j, k, R],
      'PR', 'X M i>1 1 j>0 M', '0 k>0 M R', True, 'MA', 'X M i>1 1 j>1 M 0 k>1 M', 'R', False)
    S('sk', 'No output: the work area erased.', [X, j, m, k, g, h],
      'SK2', 'X 1 M', 'j>0 M m>1 k>0 M B g>B 1 M B h>B 1 M', False,
      'N2', 'X 1', 'M j>B B m>B k>B B B g>B B B h>B B B', True)
    # ---- the power loop ----------------------------------------------------------------------
    U3 = wrd('U', 'S123')
    S('maSkip', 'To the gap.', [X, U3, R], 'MA', 'X', 'U B R', False, 'MA', 'X U', 'B R', False)
    S('mTake', 'A unit of `L` taken, the first unit of `X` appended.', [X, j, Y, g, l, h, s, t],
      'MA', 'X 0 j>1 M Y', 'B g>B 1 1 l>1 M h>B s>1 M t>1', False,
      'ME', 'X 1', 'j>1 M Y B g>B B 1 l>1 M h>B s>1 M t>1 1', False)
    S('mTakeLast', 'The last unit of `L` taken, the first unit of `X` appended.', [X, j, Y, g, h, s, t],
      'MA', 'X 0 j>1 M Y', 'B g>B 1 M h>B s>1 M t>1', False,
      'ME', 'X 1', 'j>1 M Y B g>B B M h>B s>1 M t>1 1', False)
    S('mAdv', 'A further unit of `X` appended.', [X, j, Y, g, l, h, s, t],
      'ME', 'X', '1 j>1 M Y B g>B 1 l>1 M h>B s>1 M t>1', False,
      'ME', 'X 1', 'j>1 M Y B g>B 1 l>1 M h>B s>1 M t>1 1', False)
    S('mAdvE', 'A further unit of `X` appended (`L` used up).', [X, j, Y, g, h, s, t],
      'ME', 'X', '1 j>1 M Y B g>B M h>B s>1 M t>1', False,
      'ME', 'X 1', 'j>1 M Y B g>B M h>B s>1 M t>1 1', False)
    S('mWrap', '`X` appended once: the cursor back to `X[0]`.', [X, i, R],
      'ME', 'X M 1 i>1', 'M R', False, 'MA', 'X M 0', 'i>1 M R', False)
    S('mDoneC', '`L` used up, the cursor was in `c`: to `r`.', [X, j, r, g, h, s, t],
      'MA', 'X M 0 j>1 M 1 r>1 M', 'B g>B M h>B s>1 M t>1', False,
      'MA', 'X M 1', 'j>1 M 0 r>1 M B g>B B h>B s>1 M t>1 M', False)
    S('mDoneR', '`L` used up, the cursor was in `r`: to `c`, the beep.', [X, c, j, g, h, s, t],
      'MA', 'X M 1 1 c>1 M 0 j>1 M', 'B g>B M h>B s>1 M t>1', False,
      'BEEP', 'X M 0', '1 c>1 M 1 j>1 M B g>B B h>B s>1 M t>1 M', False)
    S('cgStart', 'Compare `L` with `R`: the first units.', [X, c, Y, g, l, h, s],
      'CG1', 'X M 0 1', 'c>1 M Y B g>B 1 l>1 M h>B 1 s>1 M', False,
      'CL1', 'X M 0 1 c>1 M Y B g>B 0', 'l>1 M h>B 0 s>1 M', False)
    S('clStep', 'Compare: a further unit.', [X, l, h, n, s],
      'CL1', 'X', '1 l>1 M h>B n>0 1 s>1 M', False, 'CL1', 'X 0', 'l>1 M h>B n>0 0 s>1 M', False)
    S('clBoop', '`L > R`: the boop.', [X, l, h, n],
      'CL1', 'X', '1 l>1 M h>B 0 n>0 M', False, 'BOOP', 'X 0 l>1 M h>B 0 n>0', 'M', True)
    S('clLe', '`L <= R`: unmarked, multiply again.', [X, Y, g, m, h, n, s],
      'CL1', 'X 0 Y B g>B m>0', 'M h>B n>0 s>1 M', False,
      'MA', 'X 0', 'Y B g>B m>1 M h>B n>1 s>1 M', False)
    S('cln', 'The work area erased: the next composition.', [X, c, r, g, m, l, h, n],
      'CLN1', 'X 1 M 0 c>1 M r>1 M B g>B m>0 l>1 M h>B n>0 0', 'M', False,
      'N2', 'X 1', 'M B c>B B r>B B B g>B m>B l>B B h>B n>B B B', True)
    # ---- the next composition ----------------------------------------------------------------
    S('nx0', 'Back to `E`.', [X, g, R], 'NX0', 'X 1 M g>B', 'R', True, 'N2', 'X 1', 'M g>B R', True)
    S('n2More', '`b >= 2`: `(a + 1, b - 1)`.', [a, b, R],
      'N2', 'M 1 a>1 M 1 1 b>1', 'M R', True, 'A0', 'M 1 a>1 1 M 1 b>1', 'M R', True)
    S('n2One', '`b = 1`: `(1, a + 1)`.', [a],
      'N2', 'M 1 a>1 M 1', 'M', True, 'A0', 'M 1 M 1 a>1 1', 'M', True)
    S('a0', 'To the left wall.', [Y], 'A0', 'M Y', 'M', True, 'CA', '', 'M Y M', False)
    S('init', 'From the blank tape: `(a, b) = (1, 1)`.', [], 'I0', '', '', False, 'A0', 'M 1 M 1', 'M', True)

HEAD = """module

public import ZP.Cryptid.SegBase
public import ZP.Cryptid.LogicABC

@[expose] public section

/-! Generated by `formal/scripts/gen_abc.py`; do not edit. The segments of the abc logical machine,
each for `abcLogic` (namespace `ZP.AB.L`) and `abcLogicB` (`ZP.AB.LB`), combined in `ZP.AB`. -/
"""


def main():
    gen()
    body = ''.join(K.OUT)
    out = [HEAD]
    for ns, ll in (('ZP.AB.L', 'abcLogic'), ('ZP.AB.LB', 'abcLogicB')):
        out.append(f'namespace {ns}\n\nopen ZP.Cry\n\nabbrev LL : LTM := {ll}\n\n' + body + f'end {ns}\n\n')
    out.append('namespace ZP.AB\n\nopen ZP.Cry\n\n'
               '/-- A run passing through neither the beep nor the boop state. -/\n'
               'def R2 (c c\' : ZC) : Prop := abcLogic.Reach c c\' ∧ abcLogicB.Reach c c\'\n\n')
    for (name, vs), blk in zip(SEGS, K.OUT):
        st = blk.split('\n')
        a, b = st[2].replace('LL.Reach', 'R2'), st[3][:-len(' := by')]
        args = ' '.join(v[0] for v in vs if v[1] != 'S0') + ' ' + ' '.join(v[0] for v in vs if v[1] == 'S0')
        args += ' ' + ' '.join('h' + v[0] for v in vs if v[1] != 'S0')
        args = ' '.join(args.split())
        sig = K.bnd(vs)
        out.append(f'theorem {name} {sig} :\n{a}\n{b} :=\n  ⟨L.{name} {args}, LB.{name} {args}⟩\n\n'.replace('  :\n', ' :\n'))
    out.append('end ZP.AB\n')
    import os
    open(os.path.join(K.HERE, '..', 'ZP', 'Cryptid', 'ABCSeg.lean'), 'w').write(''.join(out))


if __name__ == '__main__':
    main()
