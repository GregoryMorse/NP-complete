#!/usr/bin/env python3
"""Generate formal/ZP/Cryptid/HadamardSeg.lean: the segment lemmas of the Hadamard logical machine
(`hadamardLogic`, formal/ZP/Cryptid/LogicHadamard.lean); ZP/Cryptid/Hadamard.lean puts them
together.  Tape `T M N  M f v m .. v m  M f v m ..` (`cryptids/hadamard.py`): the signed tally,
the order in unary, the rows (flag, then entry and mark per pair)."""
import segkit as K
from segkit import S, cnt, wrd

K.init('Hadamard', 'hadamard')

L, R = wrd('L', 'S0123'), wrd('R', 'S0123')
X, Y = wrd('X', 'S23'), wrd('Y', 'S23')
Z, W = wrd('Z', 'S123'), wrd('W', 'S123')
k, n, u, w, x = (cnt(v) for v in 'knuwx')
B01 = ('0', '1')
# the tally: empty, positive, negative; then +1, -1
TALLY = (('z', '', [], '1', '0'), ('p', '1 k>1', [k], '1 1 k>1', 'k>1'), ('n', '0 k>0', [k], 'k>0', '0 0 k>0'))


def gen():
    S('init', 'From the blank tape: `n = 4`.', [], 'I0', '', '', False, 'BA', 'M 1 1 1 1', '', False)
    # ---- build ---------------------------------------------------------------------------------
    S('ba', 'Row 1 opened.', [n], 'BA', 'M n>1', '', False, 'R1t', '', 'M n>1 M 0', False)
    S('r1Step', 'A pair of row 1 per unit of `n`.', [u, w, x],
      'R1t', '', 'M u>0 1 w>1 M 0 x>0', False, 'R1t', '', 'M u>0 0 w>1 M 0 x>0 0 0', False)
    S('r1End', 'Row 1 built; `n` restored, its first unit marked.', [n, x],
      'R1t', '', 'M 0 n>0 M 0 x>0', False, 'RWt', '', 'M 0 n>1 M 0 x>0', False)
    S('rwStep', 'A row opened per further unit of `n`.', [Z, u, w],
      'RWt', '', 'M u>0 1 w>1 M 0 Z', False, 'CPt', '', 'M u>0 0 w>1 M 0 Z M 0', False)
    S('cpHead', 'To row 1.', [R, u, w], 'CPt', '', 'M u>0 w>1 M 0 R', False, 'CPv', 'M u>0 w>1 M 0', 'R', False)
    S('cpSkip', 'A copied pair.', [L, R], 'CPv', 'L', '0 1 R', False, 'CPv', 'L 0 1', 'R', False)
    S('cpMark', 'A pair copied.', [Z, W], 'CPv', 'M Z', '0 0 W', False, 'CPt', '', 'M Z 0 1 W 0 0', False)
    S('cpEnd', 'Row 1 copied: unmark it.', [L, R], 'CPv', 'L 0 1', 'M R', False, 'UNv', 'L 0', '0 M R', True)
    S('unPair', 'A pair unmarked.', [L, R], 'UNv', 'L 0 1 0', 'R', True, 'UNv', 'L 0', '0 0 R', True)
    S('unEnd', 'Row 1 unmarked.', [Z, R], 'UNv', 'M Z M 0 0', 'R', True, 'RWt', '', 'M Z M 0 0 R', False)
    S('rwEnd', 'Every row built: `n` restored.', [Z, n], 'RWt', '', 'M n>0 M Z', False, 'SF1', 'M', 'n>1 M Z', False)
    S('sf', 'Rows 1 and 2 flagged.', [X, R, n],
      'SF1', 'M', 'n>1 M 0 X M 0 R', False, 'CAt', '', 'M n>1 M 1 X M 1 R', False)
    # ---- compare -------------------------------------------------------------------------------
    S('caHead', 'Past the tally and `n`.', [L, R, n], 'CAt', 'L', 'M n>1 M R', False, 'CAf', 'L M n>1 M', 'R', False)
    for q in ('CAf', 'CBf0', 'CBf1', 'ADf', 'ADg', 'AL3'):
        S('skip' + q, 'An unflagged row.', [L, X, R], q, 'L', '0 X M R', False, q, 'L 0 X M', 'R', False)
    S('caFlag', 'The first flagged row.', [L, R], 'CAf', 'L', '1 R', False, 'CAv', 'L 1', 'R', False)
    for a in B01:
        S('caSkip' + a, 'A marked pair.', [L, R], 'CAv', 'L', a + ' 1 R', False, 'CAv', 'L %s 1' % a, 'R', False)
        S('caMark' + a, 'The first unmarked pair: marked.', [L, X, R],
          'CAv', 'L', a + ' 0 X M R', False, 'CBf' + a, 'L %s 1 X M' % a, 'R', False)
        S('cbFlag' + a, 'The second flagged row.', [L, R], 'CBf' + a, 'L', '1 R', False, 'CBv' + a, 'L 1', 'R', False)
        for b in B01:
            S('cbSkip' + a + b, 'A marked pair.', [L, R],
              'CBv' + a, 'L', b + ' 1 R', False, 'CBv' + a, 'L %s 1' % b, 'R', False)
            for tn, tl, tv, tp, tm in TALLY:
                S('cbMark' + a + b + tn, 'The first unmarked pair: marked, the tally moved.', [Z, R] + tv,
                  'CBv' + a, (tl + ' M Z').strip(), b + ' 0 R', False,
                  'CAt', tp if a == b else tm, 'M Z %s 1 R' % b, False)
    S('chkOk', 'The rows are orthogonal.', [Z, R, n],
      'CAv', 'M n>1 M Z', 'M R', False, 'UMf', 'M n>1 M', 'Z M R', False)
    for tn, tl, tv, _, _ in TALLY[1:]:
        S('chkFail' + tn, 'The rows are not orthogonal: the tally erased.', [Z, R, n] + tv,
          'CAv', tl + ' M n>1 M Z', 'M R', False, 'CLf', 'M n>1 M', 'Z M R', False)
    # ---- orthogonal: unmark ----------------------------------------------------------------------
    for f in B01:
        S('umFlag' + f, 'A row\'s flag.', [L, R], 'UMf', 'L', f + ' R', False, 'UMv', 'L ' + f, 'R', False)
        for m in B01:
            S('umPair' + f + m, 'A pair unmarked.', [L, R], 'UMv', 'L', '%s %s R' % (f, m), False,
              'UMv', 'L %s 0' % f, 'R', False)
    S('umNext', 'The next row.', [L, R], 'UMv', 'L', 'M R', False, 'UMf', 'L M', 'R', False)
    S('umEnd', 'Unmarked.', [Z], 'UMv', 'M Z', '', False, 'ADt', '', 'M Z', False)
    # ---- the next pair of rows ---------------------------------------------------------------------
    S('adHead', 'Past `n`.', [R, n], 'ADt', '', 'M n>1 M R', False, 'ADf', 'M n>1 M', 'R', False)
    S('adI', 'Row i.', [L, X, R], 'ADf', 'L', '1 X M R', False, 'ADg', 'L 1 X M', 'R', False)
    S('adJ', 'Row j unflagged, the next row flagged.', [Z, X, R],
      'ADg', 'M Z', '1 X M 0 R', False, 'CAt', '', 'M Z 0 X M 1 R', False)
    S('adJLast', 'Row j was the last.', [Z, X, n],
      'ADg', 'M n>1 M Z', '1 X', False, 'AL3', 'M n>1 M', 'Z 0 X', False)
    S('alI', 'Row i unflagged, the next two flagged.', [Z, X, Y, R],
      'AL3', 'M Z', '1 X M 0 Y M 0 R', False, 'CAt', '', 'M Z 0 X M 1 Y M 1 R', False)
    S('alILast', 'Row i + 1 was the last: a Hadamard matrix.', [Z, X, Y],
      'AL3', 'M Z', '1 X M 0 Y', False, 'SU1', '', 'M Z 0 X M 1 Y', False)
    for b in B01:
        S('suEnd' + b, '`n += 4` over row 1, the rest erased.', [W, n],
          'SU1', '', 'M n>1 M 0 %s 0 W' % b, False, 'BA', 'M n>1 1 1 1 1', '', False)
    # ---- not orthogonal: clear, then the next matrix ----------------------------------------------
    for f in B01:
        S('clFlag' + f, 'A flag cleared.', [L, R], 'CLf', 'L', f + ' R', False, 'CLv', 'L 0', 'R', False)
        for m in B01:
            S('clPair' + f + m, 'A mark cleared.', [L, R], 'CLv', 'L', '%s %s R' % (f, m), False,
              'CLv', 'L %s 0' % f, 'R', False)
        S('clEnd' + f, 'Cleared: to the last entry.', [L], 'CLv', 'L %s 0' % f, '', False, 'INCv', 'L ' + f, '0', True)
        S('incT' + f, 'A carry.', [L, R], 'INCv', 'L %s 0 1' % f, 'R', True, 'INCv', 'L ' + f, '0 0 R', True)
        S('cross' + f, 'A carry into the previous row.', [L, R],
          'INCv', 'L %s 0 M 0 1' % f, 'R', True, 'INCv', 'L ' + f, '0 M 0 0 R', True)
    S('clNext', 'The next row.', [L, R], 'CLv', 'L', 'M R', False, 'CLf', 'L M', 'R', False)
    S('incF', 'The increment: back to the flags.', [Z, R], 'INCv', 'M Z 0 0', 'R', True, 'SF1', 'M', 'Z 0 1 R', False)
    S('incHalt', 'The counter overflows: the halt.', [L, R],
      'INCv', 'L 1 M 0 1', 'R', True, 'INCz', 'L 1', 'M 0 0 R', True)


HEAD = """module

public import ZP.Cryptid.SegBase
public import ZP.Cryptid.LogicHadamard

@[expose] public section

/-! Generated by `formal/scripts/gen_hadamard.py`; do not edit. The segments of the Hadamard
logical machine `hadamardLogic` (`ZP/Cryptid/Hadamard.lean` puts them together). -/

namespace ZP.HD

open ZP.Cry

abbrev LL : LTM := hadamardLogic

"""

if __name__ == '__main__':
    gen()
    K.write('HadamardSeg.lean', HEAD, 'ZP.HD')
