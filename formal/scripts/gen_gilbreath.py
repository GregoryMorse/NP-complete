#!/usr/bin/env python3
"""Generate formal/ZP/Cryptid/GilbreathSeg.lean: the segment lemmas of the Gilbreath logical machine
(`gilbreathLogic`, formal/ZP/Cryptid/LogicGilbreath.lean); ZP/Cryptid/Gilbreath.lean puts them
together.  Tape `M 1^d M 1^m W  B..B  old  B  new` (`cryptids/gilbreath.py`): the mirrored prime
generator (`d` the trial divisor, `m` the candidate, `W` its home wall), a gap of at least two blanks,
the array entries `1^v M`."""
import segkit as K
from segkit import S, cnt, wrd

K.init('Gilbreath', 'gilbreath')

T = wrd('T', 'S0123')
G, Y, Z = (wrd(v, 'S13') for v in ('G', 'Y', 'Z'))
a, b, c, d, e, g, h, i, j, k, m, p, r, s, x = (cnt(v) for v in 'abcdeghijkmprsx')
F = 'M B T'                     # W and what lies right of it (never read past the blank)
GAP = 'G B g>B B'               # the generator, then the gap


def gen():
    S('init', 'From the blank tape: `d = 2`, `m = 3`, the array `[2]`.', [],
      'I0', '', '', False, 'cm0', 'M 1 1 M 1 1 1 M', 'B B B B 1 1 M', True)
    # ---- compare m with d ------------------------------------------------------------------------
    S('cmStart', 'To the last unit of `m`.', [a, b, T],
      'cm0', 'M a>1 M b>1 1 M', 'B T', True, 'cmM', 'M a>1 M b>1 1', F, True)
    S('cmPair', 'A unit of `m` against one of `d`.', [a, b, k, T],
      'cmM', 'M a>1 1 k>0 M b>1 1 1', 'k>0 ' + F, True, 'cmM', 'M a>1 0 k>0 M b>1 1', '0 k>0 ' + F, True)
    S('cmEq', '`m = d`: the prime.', [k, T],
      'cmM', 'M 1 k>0 M 1', 'k>0 ' + F, True, 'PR', 'M 1 k>1 M 1 k>1', F, False)
    S('cmMexh', '`m < d`: to the trial division.', [a, k, T],
      'cmM', 'M a>1 1 1 k>0 M 1', 'k>0 ' + F, True, 'mdinit', 'M a>1 1 1 k>1 M 1 k>1', F, False)
    S('cmDexh', '`m > d`: to the trial division.', [b, k, T],
      'cmM', 'M 0 k>0 M b>1 1', '0 k>0 ' + F, True, 'mdinit', 'M 1 k>1 M b>1 1 1 k>1', F, False)
    # ---- m mod d: a hole walks d, a step per unit of m ------------------------------------------
    S('mdInit', 'The hole at the last cell of `d`.', [a, b, T],
      'mdinit', 'M a>1 1 M b>1 1', F, False, 'mdscan', 'M a>1 0 M b>1 1', F, True)
    S('mdStep', 'A unit of `m`: the hole one cell left.', [a, h, j, k, T],
      'mdscan', 'M a>1 1 0 h>1 M j>1 1 1', 'k>0 ' + F, True,
      'mdscan', 'M a>1 0 1 h>1 M j>1 1', '0 k>0 ' + F, True)
    S('mdWrap', 'A unit of `m`: the hole wraps to the last cell.', [h, j, k, T],
      'mdscan', 'M 0 h>1 1 M j>1 1 1', 'k>0 ' + F, True,
      'mdscan', 'M 1 h>1 0 M j>1 1', '0 k>0 ' + F, True)
    S('mdLast0', 'The last unit, no wrap, the hole then second last: `d ∤ m`.', [a, k, T],
      'mdscan', 'M a>1 1 0 M 1', 'k>0 ' + F, True, 'INCD0', 'M a>1 1 1 M 1 k>1', F, False)
    S('mdLast1', 'The last unit, no wrap: `d ∤ m`.', [a, h, k, T],
      'mdscan', 'M a>1 1 0 h>1 1 M 1', 'k>0 ' + F, True, 'INCD0', 'M a>1 1 1 h>1 1 M 1 k>1', F, False)
    S('mdLastW', 'The last unit wraps: `d ∣ m`.', [h, k, T],
      'mdscan', 'M 0 h>1 1 M 1', 'k>0 ' + F, True, 'NC1', 'M 1 h>1 1 M k>1 1', F, True)
    S('incd', '`d += 1`.', [d, m, T],
      'INCD0', 'M d>1 M 1 m>1', F, False, 'cm0', 'M 1 d>1 M 1 m>1 M', 'B T', True)
    # ---- next candidate: m += 1, d := 2 ---------------------------------------------------------
    S('nc2', '`d = 2`.', [m, T], 'NC1', 'M 1 1 M m>1 1', F, True, 'cm0', 'M 1 1 M 1 m>1 1 M', 'B T', True)
    S('nc3', '`d = 3`.', [m, T], 'NC1', 'M 1 1 1 M m>1 1', F, True, 'cm0', 'M 1 1 M 1 m>1 1 M', 'B T', True)
    S('nc4', '`d ≥ 4`: the rest of `d` erased.', [e, m, T],
      'NC1', 'M e>1 1 1 1 1 M m>1 1', F, True, 'cm0', 'M 1 1 M 1 m>1 1 M', 'B T', True)
    # ---- the prime p into a new block ---------------------------------------------------------
    S('xfFirst', 'The first unit of `p`.', [d, a, g, x, Y],
      'PR', 'M d>1 M a>1 1', 'M B g>B B 1 1 x>1 M Y', False,
      'XB3', 'M d>1 M a>1 0 M', 'B g>B B 1 1 x>1 M Y B 1 M', True)
    S('xfStep', 'A unit of `p`.', [d, a, j, g, x, Y, b],
      'XB3', 'M d>1 M a>1 1 j>0 M', 'B g>B B 1 1 x>1 M Y B b>1 M', True,
      'XB3', 'M d>1 M a>1 0 j>0 M', 'B g>B B 1 1 x>1 M Y B b>1 1 M', True)
    S('xfExit', '`p` copied: the first pairing of the first round.', [d, j, g, x, Y, b],
      'XB3', 'M d>1 M j>0 M', 'B g>B B 1 1 x>1 M Y B b>1 1 M', True,
      'SA', 'M d>1 M j>1 M B g>B B', '0 1 x>1 M Y B b>1 0 M', False)
    # ---- a round: A (the first old block) against B (the last new block) ------------------------
    S('pairStep', 'A unit of `A` against one of `B`.', [G, g, i, a, Y, Z, s],
      'SA', GAP, 'i>0 1 a>1 M Y B Z s>1 1 i>0 M', False,
      'SA', GAP, 'i>0 0 a>1 M Y B Z s>1 0 i>0 M', False)
    S('x1Entry', '`A ≤ B`: the rest of `B` to `D`.', [G, g, i, Y, Z, s],
      'SA', GAP, 'i>0 M Y B Z s>1 i>0 M', False,
      'E1c', GAP + ' i>0 M Y B Z s>1 i>0 M', '', True)
    S('cbStep', 'A unit of `B` to `D`.', [G, g, i, Y, Z, s, c, j],
      'E1c', GAP + ' i>0 M Y B Z s>1 1 c>0 M', 'j>0', True,
      'E1c', GAP + ' i>0 M Y B Z s>1 0 c>0 M', 'j>0 0', True)
    S('cbExitZ', '`B` copied: close `D`, unmark, erase `A`.', [G, g, i, Y, Z, c, j],
      'E1c', GAP + ' i>0 M Y B Z M c>0 M', 'j>0', True,
      'SA', GAP + ' i>B B', 'Y B Z M c>1 M j>1 M', False)
    S('cbExitE', '`B` copied (the first new block): close `D`, unmark, erase `A`.', [G, g, i, Y, c, j],
      'E1c', GAP + ' i>0 M Y B c>0 M', 'j>0', True,
      'SA', GAP + ' i>B B', 'Y B c>1 M j>1 M', False)
    S('x2EntryZ', '`A > B`: a unit of `A` to `D`.', [G, g, i, a, Y, Z],
      'SA', GAP, 'i>0 1 a>1 M Y B Z M i>0 M', False,
      'SA2', GAP, 'i>0 0 a>1 M Y B Z M i>0 M 0', False)
    S('x2EntryE', '`A > B` (the first new block): a unit of `A` to `D`.', [G, g, i, a, Y],
      'SA', GAP, 'i>0 1 a>1 M Y B i>0 M', False,
      'SA2', GAP, 'i>0 0 a>1 M Y B i>0 M 0', False)
    S('caStep', 'A unit of `A` to `D`.', [G, g, c, a, Y, Z, e, j],
      'SA2', GAP, 'c>0 1 a>1 M Y B Z e>0 M j>0', False,
      'SA2', GAP, 'c>0 0 a>1 M Y B Z e>0 M j>0 0', False)
    S('caExitZ', '`A` copied: close `D`, unmark, erase `A`.', [G, g, c, Y, Z, e, j],
      'SA2', GAP, 'c>0 M Y B Z M e>0 M j>0', False,
      'SA', GAP + ' c>B B', 'Y B Z M e>1 M j>1 M', False)
    S('caExitE', '`A` copied (the first new block): close `D`, unmark, erase `A`.', [G, g, c, Y, e, j],
      'SA2', GAP, 'c>0 M Y B e>0 M j>0', False,
      'SA', GAP + ' c>B B', 'Y B e>1 M j>1 M', False)
    # ---- old used up: the last entry must be 1 ------------------------------------------------
    S('ckOne', 'The last entry is 1: back to the generator, the next candidate.', [d, m, g, Z],
      'SA', 'M d>1 M m>1 1 M B g>B B', 'B Z M 1 M', False,
      'NC1', 'M d>1 M m>1 1', 'M B g>B B B Z M 1 M', True)
    S('ckZero', 'The last entry is 0: the halt.', [G, g, Z],
      'SA', GAP, 'B Z M M', False, 'K0', GAP + ' B Z M', 'M', True)
    S('ckBig', 'The last entry is at least 2: the halt.', [G, g, Z, r],
      'SA', GAP, 'B Z M r>1 1 1 M', False, 'K1', GAP + ' B Z M r>1 1', '1 M', True)


HEAD = """module

public import ZP.Cryptid.SegBase
public import ZP.Cryptid.LogicGilbreath

@[expose] public section

/-! Generated by `formal/scripts/gen_gilbreath.py`; do not edit. The segments of the Gilbreath
logical machine `gilbreathLogic` (`ZP/Cryptid/Gilbreath.lean` puts them together). -/

namespace ZP.GB

open ZP.Cry

abbrev LL : LTM := gilbreathLogic

"""

if __name__ == '__main__':
    gen()
    K.write('GilbreathSeg.lean', HEAD, 'ZP.GB')
