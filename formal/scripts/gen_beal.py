#!/usr/bin/env python3
"""Generate formal/ZP/Cryptid/BealSeg.lean: the segment lemmas of the Beal logical machine
(`bealLogic`, formal/ZP/Cryptid/LogicBeal.lean); ZP/Cryptid/Beal.lean puts them together.
Tape `N M L_1 M .. L_r M M  w M P' M Q M  f1 f2 M c M p` (`cryptids/beal.py`): `N` the number
tested, the powers `L_i` below it, the copy `w` of `N`, then `is_power`'s flags, base and power."""
import segkit as K
from segkit import S, cnt, wrd

K.init('Beal', 'beal')

L, R, X, Y = (wrd(v, 'S0123') for v in ('L', 'R', 'X', 'Y'))
V, A, Z = (wrd(v, 'S123') for v in ('V', 'A', 'Z'))
U = wrd('U', 'S13')
F, P = wrd('F', 'S23'), wrd('P', 'S23')
a, b, c, e, i, j, k, m, n, p, u, v, w = (cnt(x) for x in 'abceijkmnpuvw')
GAPS = (('1', 'M', []), ('2', 'M b>M M', [b]))


def gen():
    S('init', 'From the blank tape: `N = 1`, no powers.', [], 'I0', '', '', False, 'MA', '1 M', 'M', True)
    # ---- N += 1, the marks undone -------------------------------------------------------------
    for s, t in (('M', 'M'), ('1', '1'), ('0', '1')):
        S('ma' + {'M': 'M', '1': '1', '0': '0'}[s], 'Walk left, unmarking.', [L, R],
          'MA', 'L ' + s, 'R', True, 'MA', 'L', t + ' R', True)
    S('maEnd', '`N += 1`.', [R], 'MA', '1', 'R', True, 'CNb', '', '1 1 R', False)
    # ---- copy N to the end ------------------------------------------------------------------------
    S('cnStep', 'A unit of `N` copied.', [V, i, j, c],
      'CNb', 'i>0', '1 j>1 M V c>1', False, 'CNb', 'i>0 0', 'j>1 M V c>1 1', False)
    S('cnEndN0', '`N` copied, no powers yet: `is_power N`.', [i, c],
      'CNb', 'i>0', 'M M c>1', False, 'AI0', 'i>1 M', 'M c>1 M', False)
    S('cnEndN1', '`N` copied: `is_power N`.', [V, i, c],
      'CNb', 'i>0', 'M V M M c>1', False, 'AI0', 'i>1 M V M', 'M c>1 M', False)
    S('cnEndP', '`N` copied after `P\'`: to the subtraction.', [V, i, j, c],
      'CNb', 'i>0', 'M V M j>1 1 M c>1', False, 'KU', 'i>1 M V M', 'j>1 1 M c>1 M', False)
    S('kStep', 'A unit of `P\'` off the copy.', [X, k, j, n],
      'KU', 'X M k>0', '1 j>1 M n>1 1 M', False, 'KU', 'X M k>0 0', 'j>1 M n>1 M', False)
    S('kEnd', '`Q = N - P`: `is_power Q`.', [X, k, n],
      'KU', 'X M k>0', 'M n>1 M', False, 'AI0', 'X M', 'k>1 M n>1 M', False)
    # ---- is_power(w) ------------------------------------------------------------------------------
    S('aiStart', 'The area: flags `00`, `c = 2`.', [X, V, w],
      'AI0', 'X', 'V M w>1 M', False, 'CP2', 'X V M w>1 M 0 0 M 1 1', 'M', True)
    S('cpStep0', 'The first unit of `c` to `p`.', [Y, j],
      'CP2', 'Y M j>1 1', 'M', True, 'CP2', 'Y M 0 j>1', 'M 1', True)
    S('cpStepS', 'A unit of `c` to `p`.', [Y, k, j],
      'CP2', 'Y M k>0 0 j>1 1', 'M k>1 1', True, 'CP2', 'Y M k>0 0 0 j>1', 'M k>1 1 1', True)
    for f in ('00', '11'):
        S('cpEnd' + f, '`p = c`, the flags cleared.', [Y, k],
          'CP2', 'Y %s %s M k>0 0' % tuple(f), 'M k>1 1', True, 'M1', 'Y 0 0 M k>1 1 M', 'k>1 1', False)
    S('m1Step', 'A unit of `p` to multiply.', [Y, c, i, j, e],
      'M1', 'Y M c>1 M', 'i>0 1 j>1 e>0', False, 'M4', 'Y M', 'c>1 M i>0 0 j>1 e>0', False)
    S('m4Step', 'A unit of `c`: a new unit of `p`.', [Y, P, k, c],
      'M4', 'Y M k>0', '1 c>1 M P', False, 'M4', 'Y M k>0 0', 'c>1 M P 0', False)
    S('m4End', '`c` new units, less one.', [Y, P, c],
      'M4', 'Y M c>0', 'M P 0', False, 'M1', 'Y M c>1 M', 'P', False)
    S('mEnd00', '`p = c^2`: multiply again.', [Y, c, e],
      'M1', 'Y 0 0 M c>1 M', 'e>0', False, 'M1', 'Y 1 0 M c>1 M', 'e>1', False)
    for f in ('10', '11'):
        S('mEnd' + f, 'Multiplied: compare.', [Y, c, e],
          'M1', 'Y %s %s M c>1 M' % tuple(f), 'e>0', False, 'C1', 'Y %s %s M c>1 M' % tuple(f), 'e>1', False)
    S('cStep0', 'The first units of `p` and `w`.', [X, F, u, c, v],
      'C1', 'X M u>1 1 M F M c>1 M', '1 v>1', False, 'C1', 'X M 0 u>1 M F M c>1 M', '0 v>1', False)
    S('cStepS', 'A unit of `p` against one of `w`.', [X, F, k, u, c, v],
      'C1', 'X M k>0 0 u>1 1 M F M c>1 M', 'k>0 0 1 v>1', False,
      'C1', 'X M k>0 0 0 u>1 M F M c>1 M', 'k>0 0 0 v>1', False)
    for f in '01':
        S('cLT' + f, '`p < w`: multiply.', [X, k, u, c],
          'C1', 'X M k>0 u>1 1 M 1 %s M c>1 M' % f, 'k>0', False, 'M1', 'X M k>1 u>1 1 M 1 1 M c>1 M', 'k>1', False)
    S('cEQ', '`p = w`: a power.', [X, F, k, c],
      'C1', 'X M k>0 0 M F M c>1 M', 'k>0 0', False, 'TD', 'X', 'M k>1 1 M F M c>1 M k>0 0', True)
    S('cGTn', '`p > w`: the next `c`.', [X, k, c, v],
      'C1', 'X M k>0 0 M 1 1 M c>1 M', 'k>0 0 1 v>1', False, 'CP2', 'X M k>1 1 M 1 1 M c>1 1', 'M', True)
    S('cGTf', '`c^3 > w`: no power.', [X, k, c, v],
      'C1', 'X M k>0 0 M 1 0 M c>1 M', 'k>0 0 1 v>1', False, 'FD4', 'X', 'M k>1 1 M 1 0 M c>1 M k>0 0 0 v>1', True)
    # ---- the results ------------------------------------------------------------------------------
    S('tdN', '`N` is a power: the area erased, to the pairs.', [Y, A, w],
      'TD', 'Y M', 'M w>1 1 M A', True, 'PL0', 'Y M M w>1 1', 'M', True)
    S('tdQ', '`Q` is a power: the area erased, to the gcd.', [Y, A, j, n],
      'TD', 'Y M j>1 1', 'M n>1 1 M A', True, 'G5', 'Y M', 'j>1 1 M n>1 1', False)
    S('faN', '`N` is no power: erased, `N += 1`.', [Y, A, w],
      'FD4', 'Y M', 'M w>1 M A', True, 'MA', 'Y M', 'M', True)
    S('fbQ', '`Q` is no power: erased, the next `P`.', [Y, A, j],
      'FD4', 'Y 1 M j>1 1', 'M A', True, 'PL0', 'Y 1', 'M', True)
    # ---- the pairs --------------------------------------------------------------------------------
    S('plStart', 'To the first power.', [V, R, n],
      'PL0', 'n>1 M V 1', 'R', True, 'PL2', 'n>1 M', 'V 1 R', False)
    S('plSkip', 'A used power.', [X, R, k],
      'PL2', 'X', '0 k>0 M R', False, 'PL2', 'X 0 k>0 M', 'R', False)
    S('plCopy', 'The next power `P`: its first unit to `P\'`.', [X, U, j],
      'PL2', 'X', '1 j>1 M U M', False, 'PD', 'X 0', 'j>1 M U M 1', False)
    S('pdStep', 'A unit of `P` to `P\'`.', [X, U, j, p],
      'PD', 'X', '1 j>1 M U M p>1', False, 'PD', 'X 0', 'j>1 M U M p>1 1', False)
    S('pdEnd', '`P\'` copied: to the copy of `N`.', [Z, U, p],
      'PD', 'Z', 'M U M p>1', False, 'CNb', '', 'Z M U M p>1 M', False)
    S('pzEnd', 'The powers used up: `w` joins them.', [X, w],
      'PL2', 'X', 'M w>1 1 M', False, 'MA', 'X 1 w>1', 'M M', True)
    # ---- gcd(P', Q): x M gap y, x and y marked from the left ------------------------------------------
    for g, gap, gv in GAPS:
        S('gStepA' + g, 'The first pair.', [Y, i, j] + gv,
          'G5', 'Y M', '1 i>1 1 %s 1 j>1' % gap, False, 'G5', 'Y M', '0 i>1 1 %s 0 j>1' % gap, False)
        S('gStepB' + g, 'The first pair, `x = 1`.', [Y, j] + gv,
          'G5', 'Y M', '1 %s 1 j>1' % gap, False, 'G5', 'Y M', '0 %s 0 j>1' % gap, False)
        S('gStepC' + g, 'A pair.', [Y, k, i, j] + gv,
          'G5', 'Y M', 'k>0 0 1 i>1 1 %s 0 k>0 1 j>1' % gap, False,
          'G5', 'Y M', 'k>0 0 0 i>1 1 %s 0 k>0 0 j>1' % gap, False)
        S('gStepD' + g, 'A pair, the last of `x`.', [Y, k, j] + gv,
          'G5', 'Y M', 'k>0 0 1 %s 0 k>0 1 j>1' % gap, False,
          'G5', 'Y M', 'k>0 0 0 %s 0 k>0 0 j>1' % gap, False)
        S('gLT' + g, '`x < y`: `y -= x`.', [Y, k, j] + gv,
          'G5', 'Y M', 'k>0 0 %s 0 k>0 1 j>1' % gap, False, 'G5', 'Y M', 'k>1 1 %s k>M M 1 j>1' % gap, False)
        S('gGTA' + g, '`x > y`: `x -= y`.', [Y, k, i] + gv,
          'G5', 'Y M', 'k>0 0 1 i>1 1 %s 0 k>0' % gap, False, 'G5', 'Y M k>M M', '1 i>1 1 %s 1 k>1' % gap, False)
        S('gGTB' + g, '`x = y + 1`: `x -= y`.', [Y, k] + gv,
          'G5', 'Y M', 'k>0 0 1 %s 0 k>0' % gap, False, 'G5', 'Y M k>M M', '1 %s 1 k>1' % gap, False)
        S('gEQ' + g, '`x = y ≥ 2`: no counterexample, the next `P`.', [Y, a, k] + gv,
          'G5', 'Y 1 M a>M', 'k>0 0 0 %s 0 k>0 0' % gap, False, 'PL0', 'Y 1', 'M', True)
        S('gHalt' + g, '`x = y = 1`: coprime, the halt.', [Y] + gv,
          'G5', 'Y M', '0 %s 0' % gap, False, 'EQ3', 'Y M', '0 %s 0' % gap, True)


HEAD = """module

public import ZP.Cryptid.SegBase
public import ZP.Cryptid.LogicBeal

@[expose] public section

/-! Generated by `formal/scripts/gen_beal.py`; do not edit. The segments of the Beal logical
machine `bealLogic` (`ZP/Cryptid/Beal.lean` puts them together). -/

namespace ZP.BL

open ZP.Cry

abbrev LL : LTM := bealLogic

"""

if __name__ == '__main__':
    gen()
    K.write('BealSeg.lean', HEAD, 'ZP.BL')
