#!/usr/bin/env python3
"""Generate formal/ZP/Cryptid/LychrelSeg.lean: the segment lemmas of the 196 logical machine
(`lychrelLogic`, formal/ZP/Cryptid/LogicLychrel.lean), each one `check..` call of ZP/SymExec.lean,
with the fuel found by the Python mirror scripts/symexec.py.

Tokens of a tape description: `B M 0 1` are the symbols (B = 0, M = 1, '0' = 2, '1' = 3); a variable
name stands for its word; `v>c` (c one of `B M 0 1`) for the word with every symbol replaced by c.
Variables: (name, set, Lean expression of the word, hypothesis proving it lies in the set).
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
os.environ.update(LOGIC='Cryptid/LogicLychrel', ROWS='lychrelLogic', LOGICID='lychrel')
sys.path.insert(0, HERE)
import symexec as sx

SRC = open(os.path.join(HERE, '..', 'ZP', 'Cryptid', 'LogicLychrel.lean')).read()
Q = {n: int(v) for n, v in re.findall(r'def «(\w+)» : Nat := (\d+)', SRC)}
sx.Q, sx.QN = Q, {v: n for n, v in Q.items()}
SYM = {'B': 0, 'M': 1, '0': 2, '1': 3}
SETS = {'S0': [0], 'S1': [1], 'S13': [1, 3], 'S12': [1, 2], 'S123': [1, 2, 3]}

# variable kinds: a count n (word `List.replicate n 0`, always used as `n>c`) or a word
def cnt(n):
    return (n, 'S0', 'List.replicate %s 0' % n, 'rep0 %s' % n)


def wrd(n, s, expr=None, hyp=None):
    return (n, s, expr or n, hyp or 'h' + n)


def items(toks, vs):
    idx = {v[0]: i for i, v in enumerate(vs)}
    out = []
    for t in toks.split():
        if t in SYM:
            out.append(('s', SYM[t]))
        else:
            n, _, c = t.partition('>')
            out.append(('b', idx[n], SYM[c] if c else 'id'))
    return out


def lean_expr(toks, vs):
    ex = {v[0]: v for v in vs}
    parts = []
    for t in toks.split():
        if t in SYM:
            parts.append(('s', str(SYM[t])))
        else:
            n, _, c = t.partition('>')
            v = ex[n]
            if not c:
                parts.append(('w', v[2]))
            elif v[1] == 'S0':
                parts.append(('w', 'List.replicate %s %d' % (v[0], SYM[c])))
            else:
                parts.append(('w', 'List.replicate (%s).length %d' % (v[2], SYM[c])))
    if not parts:
        return '[]'
    par = lambda e: '(%s)' % e if ' ' in e and not (e.startswith('[') and e.endswith(']') and e.count('[') == 1) else e
    k, e = parts[-1]
    acc = '[%s]' % e if k == 's' else e
    for k, e in reversed(parts[:-1]):
        acc = ('%s :: %s' if k == 's' else '%s ++ %s') % (par(e), par(acc))
    return acc


def lean_items(its):
    return '[%s]' % ', '.join(sx.lean_item(i) for i in its)


OUT = []


def seg(name, doc, binders, vs, q, L, R, dl, q2, L2, R2, dl2, extra_hyps=''):
    """A segment from (q, L | R) to (q2, L2 | R2); dl: head on the last cell of L (`hd`) or on
    the first of R (`hdR`)."""
    sets = [SETS[v[1]] for v in vs]
    ls, rs, ls2, rs2 = (items(x, vs) for x in (L, R, L2, R2))
    c = (Q[q], tuple(reversed(ls)), tuple(rs), dl)
    t = (Q[q2], tuple(reversed(ls2)), tuple(rs2), dl2)
    k = sx.reachN(sets, [], c, t)
    if k is None:
        k2, end = sx.run(sets, sx.norm(c, []), limit=100000)
        raise SystemExit('%s: target not reached; stuck after %d at %s\n want %s' %
                         (name, k2, sx.show(end), sx.show(sx.norm(t, []))))
    hdn = lambda d: 'hd' if d else 'hdR'
    chk = 'check%s%s' % ('T' if dl else 'F', 'T' if dl2 else 'F')
    env = '[%s]' % ', '.join(v[2] for v in vs)
    setl = '[%s]' % ', '.join(v[1] for v in vs)
    valid = 'Valid.nil _'
    for v in reversed(vs):
        valid = 'Valid.cons (%s) (%s)' % (v[3], valid)
    s = []
    s.append('/-- %s -/' % doc)
    s.append('theorem %s %s :' % (name, binders))
    s.append('    LL.Reach (%s QLychrel.«%s» (%s) (%s))' % (hdn(dl), q, lean_expr(L, vs), lean_expr(R, vs)))
    s.append('      (%s QLychrel.«%s» (%s) (%s)) := by' % (hdn(dl2), q2, lean_expr(L2, vs), lean_expr(R2, vs)))
    s.append('  have hV : Valid %s %s := %s' % (setl, env, valid))
    s.append('  exact %s (env := %s) (E := []) (k := %d) hV trivial' % (chk, env, k))
    s.append('    (ls := %s) (rs := %s)' % (lean_items(ls), lean_items(rs)))
    s.append('    (ls\' := %s) (rs\' := %s)' % (lean_items(ls2), lean_items(rs2)))
    s.append('    (by decide +kernel) (by osimp) (by osimp) (by osimp) (by osimp)')
    OUT.append('\n'.join(s) + '\n')
    print('%-14s k=%d' % (name, k), file=sys.stderr)



A, R, T, X, Y = (wrd(x, 'S123') for x in 'ARTXY')
Pz = wrd('Pz', 'S12')
EPr, EW, Lc, Mid, EZ, ESr = (wrd(x, 'S13') for x in ('EPr', 'EW', 'Lc', 'Mid', 'EZ', 'ESr'))
k, u, v, d, n, z, a, b, c, g, r, s, q = (cnt(x) for x in 'kuvdnzabcgrsq')


def bnd(vs):
    """Binders and hypotheses for the variables."""
    ws = [x for x in vs if x[1] != 'S0']
    ns = [x for x in vs if x[1] == 'S0']
    out = ''
    if ws:
        out += '(%s : List Nat) ' % ' '.join(x[0] for x in ws)
    if ns:
        out += '(%s : Nat) ' % ' '.join(x[0] for x in ns)
    pred = {'S123': 'W123', 'S13': 'W13', 'S12': 'W12'}
    out += ' '.join('(h%s : %s %s)' % (x[0], pred[x[1]], x[0]) for x in ws)
    return out.strip()


def S(name, doc, vs, q, L, R, dl, q2, L2, R2, dl2):
    seg(name, doc, bnd(vs), vs, q, L, R, dl, q2, L2, R2, dl2)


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

public import ZP.SymExec
public import ZP.Cryptid.LogicLychrel

@[expose] public section

/-! Generated by `formal/scripts/gen_lychrel.py`; do not edit. The segments of the 196 logical
machine `lychrelLogic` (`ZP/Cryptid/Lychrel.lean` puts them together). -/

namespace ZP.Lyc

abbrev LL : LTM := lychrelLogic

def S0 : List Nat := [0]
def S1 : List Nat := [1]
def S12 : List Nat := [1, 2]
def S13 : List Nat := [1, 3]
def S123 : List Nat := [1, 2, 3]

def W12 (w : List Nat) : Prop := ∀ a ∈ w, a ∈ S12
def W13 (w : List Nat) : Prop := ∀ a ∈ w, a ∈ S13
def W123 (w : List Nat) : Prop := ∀ a ∈ w, a ∈ S123

theorem rep0 (n : Nat) : ∀ a ∈ List.replicate n 0, a ∈ S0 := by
  intro a h
  rw [List.eq_of_mem_replicate h]
  simp [S0]

theorem map_constF (c : Nat) : ∀ l : List Nat, l.map (Fn.const c).app = List.replicate l.length c
  | [] => rfl
  | _ :: l => congrArg (c :: ·) (map_constF c l)

macro "osimp" : tactic =>
  `(tactic| simp [dR, Item.den, List.getD, map_id_app, Fn.app, map_constF])

"""

if __name__ == '__main__':
    gen()
    out = os.path.join(HERE, '..', 'ZP', 'Cryptid', 'LychrelSeg.lean')
    open(out, 'w').write(HEAD + '\n'.join(OUT) + '\nend ZP.Lyc\n')
