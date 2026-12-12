#!/usr/bin/env python3
"""Generate formal/ZP/Cryptid/ErdosMoserSeg.lean: the segment lemmas of the Erdős–Moser logical
machine (`erdosMoserLogic`, formal/ZP/Cryptid/LogicErdosMoser.lean); ZP/Cryptid/ErdosMoser.lean puts
them together.  The list `b_1 M p_1 M ... b_m M p_m M M` (pair `1^b M 1^p M`, then the end `M`)."""
import segkit as K
from segkit import S, cnt, wrd

K.init('ErdosMoser', 'erdosMoser')

Z, N, L = (wrd(x, 'S13') for x in ('Z', 'N', 'L'))
X, R = (wrd(x, 'S123') for x in ('X', 'R'))
n, b, p, i, j, e, f, u, x, y = (cnt(c) for c in 'nbpijefuxy')


def gen():
    S('init', 'From the blank tape: the list `(1, 1)`, the multiply pass begins.', [],
      'I0', '', '', False, 'MU0', '', '1 M 1 M M', False)
    # ---- multiply pass: (b, p) -> (b, b p) at the end ------------------------------------------
    S('mu0', 'A pair: mark the first unit of `b`, copy it to the end.', [Z, n],
      'MU0', '', 'n>B 1 Z', False, 'CB', '0', 'Z 1', False)
    S('cbStep', 'The next unit of `b` copied.', [Z, i],
      'CB', 'i>0', '1 Z', False, 'CB', 'i>0 0', 'Z 1', False)
    S('cbEnd', '`b` copied: close the copy, unmark `b`, to `p`.', [Z, b, p],
      'CB', 'b>0 0', 'M p>1 M Z', False, 'PU', 'b>1 1 M', 'p>1 M Z M', False)
    S('puErase', 'A unit of `p` erased: another copy of `b`.', [Z, b, e, f],
      'PU', 'b>1 M', 'e>B 1 f>1 M Z', False, 'CB2', '', 'b>1 M e>B B f>1 M Z', False)
    S('cb2Step', 'The next unit of `b` appended.', [Z, i, j, e, f],
      'CB2', 'i>0', '1 j>1 M e>B f>1 M Z', False, 'CB2', 'i>0 0', 'j>1 M e>B f>1 M Z 1', False)
    S('cb2End', '`b` appended: unmark it, back to `p`.', [Z, b, e, f],
      'CB2', 'b>0 0', 'M e>B f>1 M Z', False, 'PU', 'b>1 1 M', 'e>B f>1 M Z', False)
    S('puEnd', '`p` used up: close the product, erase the old pair, the next pair.', [Z, b, e],
      'PU', 'b>1 M', 'e>B B M Z', False, 'MU0', '', 'Z M', False)
    S('muEnd', 'The old list used up: the new end, to the compare.', [N, n],
      'MU0', '', 'n>B M N', False, 'C0', 'N', 'M', True)
    # ---- compare S = p_1 + ... + p_(m-1) with P = p_m -------------------------------------------
    S('cpMark', 'A unit of `P` marked, to the units of `S`.', [X, b, x, u],
      'C0', 'X M b>1 M x>1 1 u>0 M', 'M', True, 'SPa', 'X', 'M b>1 M x>1 0 u>0 M M', True)
    S('cpOne', '`m = 1`: `S = 0 < P`.', [b, x, u],
      'C0', 'b>1 M x>1 1 u>0 M', 'M', True, 'LS1', '', 'b>1 M x>1 0 u>0 M M', False)
    S('spMark', 'A unit of `S` marked, back to `P`.', [X, R, b, x, y],
      'SPa', 'X b>1 M x>1 1 y>0', 'M R M', True, 'C0', 'X b>1 M x>1 0 y>0 M R', 'M', True)
    S('spSkip', 'A used-up `p_j`, to `p_(j-1)`.', [X, R, b, y],
      'SPa', 'X M b>1 M y>0 0', 'R', True, 'SPa', 'X', 'M b>1 M y>0 0 R', True)
    S('spEnd', '`S` used up first: `S < P`.', [R, b, y],
      'SPa', 'b>1 M y>0 0', 'R', True, 'LS1', '', 'b>1 M y>0 0 R', False)
    S('pxGo', '`P` used up: is a unit of `S` left?', [X, b, u],
      'C0', 'X M b>1 M u>0 M', 'M', True, 'SQa', 'X', 'M b>1 M u>0 M M', True)
    S('sqFound', 'A unit of `S` left: `S > P`, multiply again.', [X, R, y],
      'SQa', 'X 1 y>0', 'R', True, 'GR1', 'X 1', 'y>0 R', False)
    S('sqSkip', 'A used-up `p_j`, to `p_(j-1)`.', [X, R, b, y],
      'SQa', 'X M b>1 M y>0', 'R', True, 'SQa', 'X', 'M b>1 M y>0 R', True)
    S('sqHalt', '`S` used up too: `S = P`, the specified halt.', [R, b, y],
      'SQa', 'b>1 M y>0', 'R', True, 'SQb', '', 'b>1 M y>0 R', True)
    # ---- unmark, back to the left end ----------------------------------------------------------
    for q, q2, nx in (('GR', 'GR1', 'MU0'), ('LS', 'LS1', 'RSa')):
        S(q.lower() + 'Run', 'To the right end.', [X, R], q2, 'X', 'R', False, q + '2', 'X R', '', True)
        S(q.lower() + 'M', 'Pass an `M`.', [X, R], q + '2', 'X M', 'R', True, q + '2', 'X', 'M R', True)
        S(q.lower() + 'Pair', 'Unmark a pair.', [X, R, b, x, y], q + '2', 'X b>1 M x>1 y>0 M', 'R', True,
          q + '2', 'X', 'b>1 M x>1 y>1 M R', True)
        S(q.lower() + 'End', 'The left end.', [R], q + '2', '', 'R', True, nx, '', 'R', False)
    # ---- reset pass: (1, 1), then (b + 1, b + 1) for each pair ---------------------------------
    S('rsStart', 'Write `(1, 1)` at the end.', [L], 'RSa', '', 'L', False, 'RS0', '', 'L 1 M 1 M', False)
    S('rs0', 'A pair: mark the first unit of `b`, copy it.', [Z, n],
      'RS0', '', 'n>B 1 Z', False, 'RB', '0', 'Z 1', False)
    S('rbStep', 'The next unit of `b` copied.', [Z, i], 'RB', 'i>0', '1 Z', False, 'RB', 'i>0 0', 'Z 1', False)
    S('rbEnd', '`b + 1` closed; the second copy erases `b` from the right.', [Z, i],
      'RB', 'i>0 0', 'M Z', False, 'R2c', 'i>0', 'B M Z 1 M', True)
    S('r2cStep', 'A unit of `b` erased, one appended.', [Z, i, e],
      'R2c', 'i>0 0', 'e>B M Z', True, 'R2c', 'i>0', 'B e>B M Z 1', True)
    S('r2cEnd', '`b` erased: `+ 1`, close; erase the old pair, the next pair.', [Z, e, p],
      'R2c', '', 'e>B M p>1 M Z', True, 'RS0', '', 'Z 1 1 M', False)
    S('rsEnd', 'The old list used up: the new end, to the multiply pass.', [N, n],
      'RS0', '', 'n>B M N', False, 'MU0', '', 'N M', False)


HEAD = """module

public import ZP.Cryptid.SegBase
public import ZP.Cryptid.LogicErdosMoser

@[expose] public section

/-! Generated by `formal/scripts/gen_erdosmoser.py`; do not edit. The segments of the Erdős–Moser
logical machine `erdosMoserLogic` (`ZP/Cryptid/ErdosMoser.lean` puts them together). -/

namespace ZP.EM

open ZP.Cry

abbrev LL : LTM := erdosMoserLogic

"""

if __name__ == '__main__':
    gen()
    K.write('ErdosMoserSeg.lean', HEAD, 'ZP.EM')
