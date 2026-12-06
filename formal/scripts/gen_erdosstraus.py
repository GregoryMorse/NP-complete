#!/usr/bin/env python3
"""Generate formal/ZP/Cryptid/ErdosStrausSeg.lean: the segment lemmas of the Erdős–Straus logical
machine (`erdosStrausLogic`, formal/ZP/Cryptid/LogicErdosStraus.lean); ZP/Cryptid/ErdosStraus.lean
puts them together.  Tape `R M A M S M N M Bb M Q` (`cryptids/erdosstraus.py`): `R` the signed
`D = a y - b` (`-D` zeros or `D` ones), `A = a = 4x - n`, `S = n²`, `N = n`, `Bb = b = n x`,
`Q = b y`."""
import segkit as K
from segkit import S, cnt, wrd

K.init('ErdosStraus', 'erdosStraus')

X, R, Y = (wrd(v, 'S123') for v in ('X', 'R', 'Y'))
T, V, W = (wrd(v, 'S13') for v in ('T', 'V', 'W'))
a, b, c, d, e, f, i, j, n, p, q, r, s, u, v = (cnt(x) for x in 'abcdefijnpqrsuv')


def gen():
    S('init', 'From the blank tape: `S = N = 1`, the `n`-step.', [],
      'I0', '', '', False, 'G1', '1', 'M 1 M', False)
    # ---- n-step: S += 2n + 1, n += 1 -----------------------------------------------------------
    S('gUnit', 'A unit of `N`: two units prepended to `S`.', [i, j, u, v],
      'G1', 'i>1', 'j>1 M u>0 1 v>1 M', False, 'G1', '1', '1 i>1 j>1 M u>0 0 v>1 M', False)
    S('gDone', '`N` used up: unmark it, `S += 1`, `N += 1`.', [i, j, u],
      'G1', 'i>1', 'j>1 M u>0 M', False, 'H0', '1 i>1 j>1 M u>1 1', 'M', True)
    # ---- A := 3n ---------------------------------------------------------------------------------
    S('hStart', 'The `A | S` boundary, the first unit of `N`: three units of `A`.', [s, u],
      'H0', 's>1 M u>1 1', 'M', True, 'H1', '1', '1 1 M s>1 M 0 u>1 M', False)
    S('hUnit', 'A unit of `N`: three units prepended to `A`.', [i, j, s, u, v],
      'H1', 'i>1', 'j>1 M s>1 M u>0 1 v>1 M', False, 'H1', '1', '1 1 i>1 j>1 M s>1 M u>0 0 v>1 M', False)
    S('hDone', '`N` used up: unmark it, the `R | A` boundary.', [i, j, s, u],
      'H1', 'i>1', 'j>1 M s>1 M u>0 M', False, 'J1', 'M', 'i>1 j>1 M s>1 M u>1 M', False)
    # ---- Bb := S ---------------------------------------------------------------------------------
    S('jUnit', 'A unit of `S` appended to `Bb`.', [a, u, v, n, b],
      'J1', 'M', 'a>1 M u>0 1 v>1 M n>1 M b>1', False, 'J1', 'M', 'a>1 M u>0 0 v>1 M n>1 M b>1 1', False)
    S('jDone', '`S` used up: unmark it, close `Bb`.', [a, u, n, b],
      'J1', 'M', 'a>1 M u>0 M n>1 M b>1 1', False, 'K2', 'M a>1 M u>1 M n>1 M b>1 1', 'M', True)
    # ---- R := -b ---------------------------------------------------------------------------------
    S('kUnit', 'A unit of `Bb`: a zero prepended to `R`.', [X, c, d],
      'K2', 'X M c>1 1', 'd>0 M', True, 'K2', '0 X M c>1', '0 d>0 M', True)
    S('kDone', '`Bb` used up: unmark it, the first `y`-step.', [X, d],
      'K2', 'X M', 'd>0 M', True, 'Y0', 'X M d>1', 'M', True)
    # ---- y-step: R += a, Q += b ------------------------------------------------------------------
    S('y0Walk', 'To the left end.', [X, R], 'Y0', 'X', 'R', True, 'Y1', '', 'X R', False)
    S('y1Neg', 'Over `R < 0` to `A`.', [r, T], 'Y1', '', 'r>0 M T', False, 'Y2', 'r>0 M', 'T', False)
    S('y1Pos', 'Over `R ≥ 0` to `A`.', [r, T], 'Y1', '', 'r>1 M T', False, 'Y2', 'r>1 M', 'T', False)
    S('y2Neg', 'A unit of `A`, `R < 0`: a zero of `R` erased.', [r, i, T],
      'Y2', 'r>0 0 M i>0', '1 T', False, 'Y2', 'r>0 M i>0 0', 'T', False)
    S('y2Zero', 'A unit of `A`, `R = 0`: `R = 1`.', [i, T],
      'Y2', 'M i>0', '1 T', False, 'Y2', '1 M i>0 0', 'T', False)
    S('y2Pos', 'A unit of `A`, `R > 0`: a unit prepended to `R`.', [p, i, T],
      'Y2', '1 p>1 M i>0', '1 T', False, 'Y2', '1 1 p>1 M i>0 0', 'T', False)
    S('y2End', '`A` used up: unmark it, to the end of `Bb`.', [X, i, V, b, q],
      'Y2', 'X M i>0', 'M V M b>1 M q>1', False, 'Z2', 'X M i>1 M V M b>1', 'M q>1', True)
    S('zUnit', 'A unit of `Bb` appended to `Q`.', [Y, c, d, q],
      'Z2', 'Y M c>1 1', 'd>0 M q>1', True, 'Z2', 'Y M c>1', '0 d>0 M q>1 1', True)
    S('zEnd', '`Bb` used up: unmark it, to the sign of `R`.', [Y, d, q],
      'Z2', 'Y M', 'd>0 M q>1', True, 'W1', '', 'Y M d>1 M q>1', False)
    S('w1Neg', '`D < 0`: the next `y`.', [r, T], 'W1', '', '0 r>0 M T', False, 'Y2', '0 r>0 M', 'T', False)
    S('w1Zero', '`D = 0`: the next `y`.', [T], 'W1', '', 'M T', False, 'Y2', 'M', 'T', False)
    S('w1Pos', '`D > 0`: compare `D` with `b`.', [p, V, b, q],
      'W1', '', '1 p>1 M V M b>1 M q>1', False, 'C2', '0', 'p>1 M V M b>1 M q>1', False)
    # ---- D vs b ----------------------------------------------------------------------------------
    S('cUnit', 'A unit of `D` against a unit of `Bb`.', [i, j, V, c, d, q],
      'C2', 'i>0 0', '1 j>1 M V M c>1 1 d>0 M q>1', False,
      'C2', 'i>0 0 0', 'j>1 M V M c>1 0 d>0 M q>1', False)
    S('cBig', '`Bb` used up first: `D > b`, the next `x`.', [i, j, V, d, q],
      'C2', 'i>0 0', 'j>1 M V M d>0 M q>1', False, 'XR', 'i>0 0 j>1 M V M', 'd>0 M q>1', False)
    S('cLe', '`D` used up: `D ≤ b`, unmark all, the test.', [i, V, c, d, q],
      'C2', 'i>0 0', 'M V M c>1 1 d>0 M q>1', False, 'T1', '1 i>1 M V M c>1 1 d>1 M q>1', '', True)
    # ---- D | Q -----------------------------------------------------------------------------------
    for sfx, qm, qm2 in (('0', '', '0'), ('', 'u>0 0 ', 'u>0 0 0')):
        vs = [e, f, W, v] + ([u] if sfx == '' else [])
        S('tStep' + sfx, 'A unit of `Q`: the mark of `D` advances.', vs,
          'T1', 'e>0 1 1 f>1 M W M ' + qm + '1 v>1', '', True,
          'T1', 'e>0 0 1 f>1 M W M ' + (qm2 if sfx == '' else '0') + ' v>1', '', True)
        S('tReset' + sfx, 'A unit of `Q` completes `D`: the marks reset.', [e, W, v] + vs[4:],
          'T1', 'e>0 1 M W M ' + qm + '1 v>1', '', True,
          'T1', '1 e>1 M W M ' + (qm2 if sfx == '' else '0') + ' v>1', '', True)
    S('tDiv', '`Q` used up, `D` unmarked: `D | Q`, a solution, the next `n`.', [f, a, s, n, b, u],
      'T1', '1 f>1 M a>1 M 1 s>1 M n>1 M b>1 M u>0 0', '', True, 'G1', '1', 's>1 M n>1 M', False)
    S('tNot', '`Q` used up, `D` marked: unmark all, the next `y`.', [e, f, W, u],
      'T1', 'e>0 0 f>1 M W M u>0 0', '', True, 'Y0', '1 e>1 f>1 M W M u>1 1', '', True)
    # ---- next x: a -= 4, b -= n ------------------------------------------------------------------
    S('xNext', 'Erase `R` and `Q`, `a -= 4` (`a ≥ 5`), to `b -= n`.', [i, j, a, s, n, d, q],
      'XR', 'i>0 0 j>1 M 1 1 1 1 1 a>1 M s>1 M n>1 M', 'd>0 M q>1', False,
      'XN2', 'M 1 a>1 M s>1 M n>1 M d>1', 'M', True)
    for k, (q2, lft) in enumerate((('XA2', ''), ('XA3', ''), ('XA4', ''), ('XA5', 'M')), 1):
        S('xHalt%d' % k, '`a = %d`: no `x` left, the specified halt.' % k, [i, j, s, n, d, q],
          'XR', 'i>0 0 j>1 M ' + '1 ' * k + 'M s>1 M n>1 M', 'd>0 M q>1', False,
          q2, lft, 'M s>1 M n>1 M d>1 M', False)
    S('xnUnit', 'A unit of `N`: a unit of `Bb` dropped.', [Y, c, d, e],
      'XN2', 'Y M c>1 1 d>0 M e>1 1', 'M', True, 'XN2', 'Y M c>1 0 d>0 M e>1', 'M', True)
    S('xnDone', '`N` used up: unmark it, `R := -b`.', [Y, d, e],
      'XN2', 'Y M d>0 M e>1', 'M', True, 'K2', 'Y M d>1 M e>1', 'M', True)


HEAD = """module

public import ZP.Cryptid.SegBase
public import ZP.Cryptid.LogicErdosStraus

@[expose] public section

/-! Generated by `formal/scripts/gen_erdosstraus.py`; do not edit. The segments of the Erdős–Straus
logical machine `erdosStrausLogic` (`ZP/Cryptid/ErdosStraus.lean` puts them together). -/

namespace ZP.ES

open ZP.Cry

abbrev LL : LTM := erdosStrausLogic

"""

if __name__ == '__main__':
    gen()
    K.write('ErdosStrausSeg.lean', HEAD, 'ZP.ES')
