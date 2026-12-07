#!/usr/bin/env python3
"""Generate formal/ZP/Cryptid/LychrelSeg.lean: the segment lemmas of the 196 logical machine
(`lychrelLogic`, formal/ZP/Cryptid/LogicLychrel.lean), each one `check..` call of ZP/SymExec.lean,
with the fuel found by the Python mirror scripts/symexec.py.

Tokens of a tape description: `B M 0 1` are the symbols (B = 0, M = 1, '0' = 2, '1' = 3); a variable
name stands for its word; `v>c` (c one of `B M 0 1`) for the word with every symbol replaced by c.
Variables: (name, set, Lean expression of the word, hypothesis proving it lies in the set).
"""
import segkit as K
from segkit import S, cnt, wrd

K.init('Lychrel', 'lychrel')


A, R, T, X, Y = (wrd(x, 'S123') for x in 'ARTXY')
Pz = wrd('Pz', 'S12')
EPr, EW, Lc, Mid, EZ, ESr = (wrd(x, 'S13') for x in ('EPr', 'EW', 'Lc', 'Mid', 'EZ', 'ESr'))
k, u, v, d, n, z, a, b, c, g, r, s, q = (cnt(x) for x in 'kuvdnzabcgrsq')


def gen():
    # ---- initialisation and compare --------------------------------------------------------------
    init = '1 M 1 M 1 M M ' + '1 ' * 7 + 'M ' + '1 ' * 10 + 'M 1 1 M'
    S('init', 'From the blank tape: `0 M`, `P = 000`, `M`, `S = 196`, the first digit round begins.',
      [], 'I0', '', '', False, 'AU', '0 M', init, False)
    S('cqStart', 'A compare pass starts.', [X], 'CQ', '0', 'M X', False, 'CQm', '0 M', 'X', False)
    S('cqmZ', '`CQm` passes a matched block.', [A, d, R], 'CQm', 'A', '0 d>0 M R', False, 'CQm', 'A 0 d>0 M', 'R', False)
    S('xnmU', '`XNm` passes a block of `P`.', [A, d, R], 'XNm', 'A', '1 d>1 M R', False, 'XNm', 'A 1 d>1 M', 'R', False)
    S('xamU', '`XAm` passes a block of `P`.', [A, d, R], 'XAm', 'A', '1 d>1 M R', False, 'XAm', 'A 1 d>1 M', 'R', False)
    S('mk0N', 'Mark the first unit of `P_j`, which goes on.', [A, u, R],
      'CQm', 'A', '1 1 u>1 M R', False, 'XNm', 'A 0 1 u>1 M', 'R', False)
    S('mk0A', 'Mark the only unit of `P_j`.', [A, R], 'CQm', 'A', '1 M R', False, 'XAm', 'A 0 M', 'R', False)
    S('mkSN', 'Mark a later unit of `P_j`, which goes on.', [A, k, u, R],
      'CQm', 'A', '0 k>0 1 1 u>1 M R', False, 'XNm', 'A 0 0 k>0 1 u>1 M', 'R', False)
    S('mkSA', 'Mark the last unit of `P_j`.', [A, k, R],
      'CQm', 'A', '0 k>0 1 M R', False, 'XAm', 'A 0 0 k>0 M', 'R', False)
    PN, PA = '0 M Pz 0 k>0 1 u>1 M EPr', '0 M Pz 0 k>0 M EPr'
    SN, SA = 'M g>M Pz k>0 1 1 v>1 M ESr', 'M g>M Pz k>0 1 M ESr'
    S('cmpNN', 'Both blocks go on: the next unit.', [Pz, k, u, EPr, g, v, ESr], 'XNm', PN, SN, False,
      'CQm', '0 M', 'Pz 0 k>0 1 u>1 M EPr M g>M Pz 0 k>0 1 v>1 M ESr', False)
    S('cmpAA', 'Both blocks end: the next block.', [Pz, k, EPr, g, ESr], 'XAm', PA, SA, False,
      'CQm', '0 M', 'Pz 0 k>0 M EPr M g>M Pz 0 k>0 M ESr', False)
    S('cmpNA', '`S_j` ends first: no palindrome.', [Pz, k, u, EPr, g, ESr], 'XNm', PN, SA, False,
      'RS', '0 M Pz 0 k>0 1 u>1 M EPr M g>M Pz', '1 k>1 M ESr', True)
    S('cmpAN', '`P_j` ends first: no palindrome.', [Pz, k, EPr, g, v, ESr], 'XAm', PA, SN, False,
      'RS', '0 M Pz 0 k>0 M EPr M g>M Pz', '1 k>1 1 v>1 M ESr', True)
    S('rsZ', '`RS` unmarks a block.', [A, d, R], 'RS', 'A 0 d>0 M', 'R', True, 'RS', 'A', '1 d>1 M R', True)
    S('rsC', '`RS` unmarks `P_j` and passes the rest of `P` and the garbage.', [Pz, k, a, EPr, g, R],
      'RS', '0 M Pz 0 k>0 a>1 M EPr M g>M', 'R', True, 'RS', '0 M Pz', '1 k>1 a>1 M EPr M g>M R', True)
    S('rsD', 'The separator: the first digit round begins.', [R], 'RS', '0 M', 'R', True, 'AU', '0 M', 'R', False)
    # ---- one digit -------------------------------------------------------------------------------
    S('pbody', 'A unit of `P_j` (not its last) to the right end.', [A, r, Mid, n],
      'AU', 'A', '1 1 r>1 M Mid n>1', False, 'AU', 'A 0', '1 r>1 M Mid 1 n>1', False)
    S('plast', 'The last unit of `P_j`, then back to `S_j`.', [A, EPr, g, s, EW, n],
      'AU', 'A', '1 M EPr M g>M 1 s>1 M EW n>1', False, 'TSL', 'A 0 M EPr M g>M 1 s>1 M EW', '1 n>1', True)
    S('tslU', '`TSL` passes a block.', [A, d, R], 'TSL', 'A 1 d>1 M', 'R', True, 'TSL', 'A', '1 d>1 M R', True)
    S('sret', '`TSL` finds the next unit of `S_j`.', [Y, g, r, R],
      'TSL', 'Y M M g>M 1 r>1 M', 'R', True, 'SU', 'Y M M g>M', '1 r>1 M R', False)
    S('sbody', 'A unit of `S_j` (not its last) to the right end.', [Y, g, r, EW, n],
      'SU', 'Y M M g>M', '1 1 r>1 M EW n>1', False, 'TSL', 'Y M M M g>M 1 r>1 M EW', '1 n>1', True)
    S('slast', 'The last unit of `S_j`.', [Y, g, EW, n],
      'SU', 'Y M M g>M', '1 M EW n>1', False, 'K1', 'Y M M M g>M M EW n>1', '1', True)
    for m in range(1, 11):
        S('cnt%d' % m, 'A new block of %d units: digit %d, no carry.' % (m + 1, m), [X],
          'K1', 'X M ' + '1 ' * m, '1', True, 'CL0', '', 'X M ' + '1 ' * m + 'M', True)
    S('cntC', 'A new block of `z + 12` units: digit `z`, carry.', [X, z],
      'K1', 'X M z>1 ' + '1 ' * 11, '1', True, 'CL0', '', 'X M 1 z>1 M 1', True)
    S('cp0', 'The copy starts: the left end, the first unit.', [T, z, c],
      'CL0', '', 'T M 1 z>1 M c>1', True, 'CR', '1', 'M T M z>1 0 M c>1', False)
    S('cpb', 'One more unit copied.', [a, T, b, c],
      'CR', '1', 'a>1 M T M b>1 1 0 a>0 M c>1', False, 'CR', '1', '1 a>1 M T M b>1 0 0 a>0 M c>1', False)
    S('cpe', 'The copy ends: the marks undone, to `P_(j+1)`.', [a, Lc, Pz, q, Mid, c],
      'CR', '1', 'a>1 M Lc 0 M Pz 0 q>0 M Mid M 0 a>0 M c>1', False,
      'AU', '1 a>1 M Lc 0 M Pz 0 q>0 M', 'Mid M 1 a>1 M c>1', False)
    # ---- round end -------------------------------------------------------------------------------
    S('er0', 'Round end without a carry: the new `P` and `S`, a new separator.', [Lc, Pz, g, EZ],
      'AU', 'Lc 0 M Pz', 'M g>M EZ M', False, 'CQ', '0', 'M Lc M M Pz>M M g>M EZ M', False)
    S('er1', 'Round end with a carry: the digit-1 block.', [Lc, Pz, g, EZ],
      'AU', 'Lc 0 M Pz', 'M g>M EZ 1', False, 'CL0', '', 'Lc 0 M Pz M g>M EZ 1 1 M', True)


HEAD = """module

public import ZP.Cryptid.SegBase
public import ZP.Cryptid.LogicLychrel

@[expose] public section

/-! Generated by `formal/scripts/gen_lychrel.py`; do not edit. The segments of the 196 logical
machine `lychrelLogic` (`ZP/Cryptid/Lychrel.lean` puts them together). -/

namespace ZP.Lyc

open ZP.Cry

abbrev LL : LTM := lychrelLogic

"""

if __name__ == '__main__':
    gen()
    K.write('LychrelSeg.lean', HEAD, 'ZP.Lyc')
