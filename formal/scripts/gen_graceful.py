#!/usr/bin/env python3
"""Generate formal/ZP/Cryptid/GracefulSeg.lean: the segment lemmas of the graceful tree logical machine
(`gracefulLogic`, formal/ZP/Cryptid/LogicGraceful.lean); ZP/Cryptid/Graceful.lean puts them together.
Tape `T M N  M f G .. G  M f G .. G ..` (`cryptids/graceful.py`): the signed tally, `n` in unary (its
first cell the check mode), the rows (a flag, then a group `m v d e r` per column).

A token `?x` is a bit: the segment is checked for both values, and a lemma for any `x : Bool`
(the cell `cv x`) collects the cases."""
import itertools
import segkit as K
from segkit import cnt, wrd

K.init('Graceful', 'graceful')

L, R = wrd('L', 'S0123'), wrd('R', 'S0123')
X, W, W2, W3, T = (wrd(v, 'S23') for v in ('X', 'W', 'W2', 'W3', 'T'))
Y = wrd('Y', 'S123')
a, b, c, k, z = (cnt(v) for v in 'abckz')
G5 = '?m ?v ?d ?e ?r'


def lean_expr(toks, vs):
    """segkit.lean_expr, with `?x` the cell `cv x`."""
    ex = {v[0]: v for v in vs}
    parts = []
    for t in toks.split():
        if t in K.SYM:
            parts.append(('s', str(K.SYM[t])))
        elif t.startswith('?'):
            parts.append(('s', '(cv %s)' % t[1:]))
        else:
            n, _, ch = t.partition('>')
            v = ex[n]
            if not ch:
                parts.append(('w', v[2]))
            elif v[1] == 'S0':
                parts.append(('w', 'List.replicate %s %d' % (v[0], K.SYM[ch])))
            else:
                parts.append(('w', 'List.replicate (%s).length %d' % (v[2], K.SYM[ch])))
    if not parts:
        return '[]'
    par = lambda e: '(%s)' % e if ' ' in e and not e.startswith('(') and not (
        e.startswith('[') and e.endswith(']') and e.count('[') == 1) else e
    kd, e = parts[-1]
    acc = '[%s]' % e if kd == 's' else e
    for kd, e in reversed(parts[:-1]):
        acc = ('%s :: %s' if kd == 's' else '%s ++ %s') % (par(e), par(acc))
    return acc


def S(name, doc, vs, q, L_, R_, dl, q2, L2, R2, dl2):
    bits = []
    for s in (L_, R_, L2, R2):
        for t in s.split():
            if t.startswith('?') and t[1:] not in bits:
                bits.append(t[1:])
    if not bits:
        return K.S(name, doc, vs, q, L_, R_, dl, q2, L2, R2, dl2)
    cases = []
    for combo in itertools.product('01', repeat=len(bits)):
        env = dict(zip(bits, combo))
        sub = lambda s: ' '.join(env[t[1:]] if t.startswith('?') else t for t in s.split())
        nm = '%s_%s' % (name, ''.join(combo))
        K.S(nm, '%s (%s)' % (doc, ''.join(combo)), vs, q, sub(L_), sub(R_), dl, q2, sub(L2), sub(R2), dl2)
        cases.append(nm)
    ws = [x for x in vs if x[1] != 'S0']
    ns = [x for x in vs if x[1] == 'S0']
    args = ' '.join([x[0] for x in ws] + [x[0] for x in ns] + ['h' + x[0] for x in ws])
    hdn = lambda d: 'hd' if d else 'hdR'
    s = ['/-- %s -/' % doc,
         'theorem %s (%s : Bool) %s :' % (name, ' '.join(bits), K.bnd(vs)),
         '    LL.Reach (%s %s.«%s» (%s) (%s))' % (hdn(dl), K.QNS, q, lean_expr(L_, vs), lean_expr(R_, vs)),
         '      (%s %s.«%s» (%s) (%s)) := by' % (hdn(dl2), K.QNS, q2, lean_expr(L2, vs), lean_expr(R2, vs)),
         '  %s' % ' <;> '.join('cases %s' % x for x in bits)]
    s += ['  · exact %s %s' % (nm, args) for nm in cases]
    K.OUT.append('\n'.join(s) + '\n')


def gen():
    # ---- build -----------------------------------------------------------------------------------
    S('init', 'From the blank tape: `n = 2`.', [], 'I0', '', '', False, 'BA', 'M 1 1', '', False)
    S('ba', 'Row 0 opened, its first group.', [b],
      'BA', 'M 1 1 b>1', '', False, 'B1n', 'M', '0 0 b>1 M 0 0 0 0 0 0', False)
    S('b1Step', 'A group of row 0 per further unit of `n`.', [a, b, z],
      'B1n', 'M', 'a>0 1 b>1 M 0 z>0', False, 'B1n', 'M', '0 a>0 b>1 M 0 z>0 0 0 0 0 0', False)
    S('b1End', 'Row 0 built.', [c, z],
      'B1n', 'M', '0 c>0 M 0 z>0', False, 'RWn', 'M', '0 c>1 M 0 z>0', False)
    S('rwStart', 'A new row opened; to the last row.', [a, b, Y, W],
      'RWn', 'M', 'a>0 1 b>1 Y M W', False, 'CPf', 'M a>0 0 b>1 Y M', 'W M 0', False)
    S('cpFlag', 'The flag of the copied row.', [L, R], 'CPf', 'L', '?f R', False, 'CPm', 'L ?f', 'R', False)
    S('cpSkip', 'A copied group.', [L, R], 'CPm', 'L', '1 ?v ?d ?e ?r R', False,
      'CPm', 'L 1 ?v ?d ?e ?r', 'R', False)
    S('cpCopy', 'A group copied: `0 0 0 e 0` appended.', [L, W, W2, W3],
      'CPm', 'L M W', '0 ?v ?d ?x ?r W2 M W3', False, 'CPf', 'L M', 'W 1 ?v ?d ?x ?r W2 M W3 0 0 0 ?x 0', False)
    S('cpDone', 'Copied.', [L, R], 'CPm', 'L', 'M R', False, 'FE', 'L M', 'R', False)
    S('fe0', 'Row 1: `e = r = 1`.', [Y, R], 'FE', 'M Y', '0 0 0 0 0 0 R', False, 'RWn', 'M', 'Y 0 0 0 0 1 1 R', False)
    S('fe1', '`r = 1`.', [L, R], 'FE', 'L', '0 0 0 0 1 0 R', False, 'FEm', 'L 0 0 0 0 1 1', 'R', False)
    S('feSkip', 'A unit of `e`.', [L, R], 'FEm', 'L', '0 0 0 1 0 R', False, 'FEm', 'L 0 0 0 1 0', 'R', False)
    S('feEnd', '`e` one more.', [Y, R], 'FEm', 'M Y', '0 0 0 0 R', False, 'RWn', 'M', 'Y 0 0 0 1 R', False)
    S('rwEnd', 'Every row built: `n` restored.', [a, R],
      'RWn', 'M', 'a>0 M R', False, 'CAn', 'M', 'a>1 M R', False)
    # ---- a candidate ------------------------------------------------------------------------------
    S('caN', 'Mode 0.', [k, R], 'CAn', 'M', '?x k>1 M R', False, 'CAf', 'M 0 k>1 M', 'R', False)
    S('caF', 'A flag cleared.', [L, R], 'CAf', 'L', '?f R', False, 'CAm', 'L 0', 'R', False)
    S('caG', 'A group: mark cleared, `d := v`.', [L, R], 'CAm', 'L', G5 + ' R', False,
      'CAm', 'L 0 ?v ?v ?e ?r', 'R', False)
    S('caM', 'The next row.', [L, R], 'CAm', 'L', 'M R', False, 'CAf', 'L M', 'R', False)
    S('caEnd', 'To the sweep.', [Y], 'CAm', 'M Y', '', False, 'SWn', 'M', 'Y', False)
    # ---- the sweep ---------------------------------------------------------------------------------
    S('swN', 'Past `n`.', [L, X, R], 'SWn', 'L', 'X M R', False, 'SWf', 'L X M', 'R', False)
    S('swRow', 'A flagged row.', [L, X, R], 'SWf', 'L', '1 X M R', False, 'SWf', 'L 1 X M', 'R', False)
    S('swFlag', 'The first unflagged row: flagged.', [L, R], 'SWf', 'L', '0 R', False, 'SWm', 'L 1', 'R', False)
    S('swMk', 'A marked group.', [L, R], 'SWm', 'L', '1 ?v ?d ?e ?r R', False, 'SWm', 'L 1 ?v ?d ?e ?r', 'R', False)
    for x in '01':
        S('swEq' + x, 'The first unmarked group, `d = e`.', [T, Y, R],
          'SWm', 'T M Y', '0 ?v %s %s ?r R' % (x, x), False, 'SWn', 'T M', 'Y 1 ?v %s %s ?r R' % (x, x), False)
    for nm, de, cases in (('swTP', '1 0', (('z', '', [], '1'), ('p', '1 k>1', [k], '1 1 k>1'),
                                          ('n', '0 k>0', [k], 'B k>0'))),
                          ('swTN', '0 1', (('z', '', [], '0'), ('p', '1 k>1', [k], 'B k>1'),
                                          ('n', '0 k>0', [k], '0 0 k>0')))):
        for tn, tl, tv, tr in cases:
            S(nm + tn, 'The first unmarked group, `d ≠ e`: the tally moved.', tv + [Y, R],
              'SWm', (tl + ' M Y').strip(), '0 ?v %s ?r R' % de, False,
              'SWn', tr + ' M', 'Y 1 ?v %s ?r R' % de, False)
    S('chkOk', 'A column balanced: the flags cleared.', [X, Y, W],
      'SWf', 'M X M Y', '1 W', False, 'CFf', 'M X M', 'Y 1 W', False)
    S('chkFail', 'A column unbalanced: to the next labeling.', [T, Y, W],
      'SWf', '?a T M Y M', '1 W', False, 'NLf', '?a T M Y M', '1 W', False)
    S('cfRow', 'A flag cleared.', [L, X, R], 'CFf', 'L', '?f X M R', False, 'CFf', 'L 0 X M', 'R', False)
    S('cfEnd', 'The last flag cleared: the next column.', [Y, X], 'CFf', 'M Y', '?f X', False, 'SWn', 'M', 'Y 0 X', False)
    S('dn0', 'The labels pass: the differences.', [k, Y, R],
      'SWm', 'M 0 k>1 M Y', 'M R', False, 'CLn', 'M 1', 'k>1 M Y M R', False)
    S('dn1', 'The differences pass: the next tree.', [k, Y, R],
      'SWm', 'M 1 k>1 M Y', 'M R', False, 'GRn', 'M 1', 'k>1 M Y M R', False)
    # ---- the differences ----------------------------------------------------------------------------
    S('clN', 'Past `n`.', [L, k, R], 'CLn', 'L', 'k>1 M R', False, 'CLf', 'L k>1 M', 'R', False)
    S('clF', 'A flag cleared.', [L, R], 'CLf', 'L', '?f R', False, 'CLm', 'L 0', 'R', False)
    S('clG', 'A group: mark and `d` cleared.', [L, R], 'CLm', 'L', G5 + ' R', False,
      'CLm', 'L 0 ?v 0 ?e ?r', 'R', False)
    S('clM', 'The next row.', [L, R], 'CLm', 'L', 'M R', False, 'CLf', 'L M', 'R', False)
    S('clEnd', 'To row 1.', [k, X, Y], 'CLm', 'M k>1 M 0 X M Y', '', False, 'DLa', 'M k>1 M 0 X M', 'Y', False)
    S('dlStart', 'Row `i` and row `i - 1` flagged, the first unit of `r` spent.', [Y, X, R],
      'DLa', 'M Y M 0 X M', '0 0 R', False, 'WK2', 'M', 'Y M 1 X M 1 1 R', False)
    for q, q2 in (('WK2', 'WKf'), ('MV2', 'MVf'), ('HA2', 'HAf'), ('FN2', 'FNf')):
        S(q.lower(), 'Past `n`.', [k, R], q, 'M', 'k>1 M R', False, q2, 'M k>1 M', 'R', False)
    for q, nm in (('WKf', 'wkSkip'), ('WKg', 'wgSkip'), ('MVf', 'mvSkip'), ('HAf', 'haSkip'),
                  ('HBf0', 'hbSkip0'), ('HBf1', 'hbSkip1'), ('FNf', 'fnSkip'), ('FNg', 'fgSkip')):
        S(nm, 'An unflagged row.', [L, X, R], q, 'L', '0 X M R', False, q, 'L 0 X M', 'R', False)
    S('wkUp', 'The upper flag.', [L, X, R], 'WKf', 'L', '1 X M R', False, 'WKg', 'L 1 X M', 'R', False)
    for q, q2, nm in (('WKg', 'WKm', 'wkRow'), ('HAf', 'HAm', 'haHit'), ('HBf0', 'HBm0', 'hbHit0'),
                      ('HBf1', 'HBm1', 'hbHit1')):
        S(nm, 'A flagged row.', [L, R], q, 'L', '1 R', False, q2, 'L 1', 'R', False)
    for q, nm in (('WKm', 'wkMk'), ('HAm', 'haMk'), ('HBm0', 'hbMk0'), ('HBm1', 'hbMk1')):
        S(nm, 'A marked group.', [L, R], q, 'L', '1 ?v ?d ?e ?r R', False, q, 'L 1 ?v ?d ?e ?r', 'R', False)
    S('wkMove', 'A further unit of `r`: the upper flag up.', [Y, R],
      'WKm', 'M Y', '0 ?v ?d ?e 1 R', False, 'MV2', 'M', 'Y 1 ?v ?d ?e 1 R', False)
    S('wkStop', '`r` spent.', [L, W, R],
      'WKm', 'L M W', '0 ?v ?d ?e 0 R', False, 'CMf', 'L M', 'W 1 ?v ?d ?e 0 R', False)
    S('wkFullM', '`r` spent, every group.', [L, W, R], 'WKm', 'L M W', 'M R', False, 'CMf', 'L M', 'W M R', False)
    S('wkFullB', '`r` spent, every group (the last row).', [L, W], 'WKm', 'L M W', '', False, 'CMf', 'L M', 'W', False)
    S('mvHit', 'The upper flag moved up a row.', [Y, X, R],
      'MVf', 'M Y M ?f X M', '1 R', False, 'WK2', 'M', 'Y M 1 X M 0 R', False)
    S('cmF', 'Row `i`.', [L, R], 'CMf', 'L', '1 R', False, 'CMm', 'L 1', 'R', False)
    for q, nm, out in (('CMm', 'cmG', '0 ?v ?d ?e ?r'), ('FPm', 'fpG', '0 ?v ?d ?e ?r'),
                       ('FQm', 'fqG', '0 ?v ?d ?e ?r')):
        S(nm, 'A mark cleared.', [L, R], q, 'L', G5 + ' R', False, q, 'L ' + out, 'R', False)
    S('cmEndM', 'Unmarked: to the comparison.', [Y, R], 'CMm', 'M Y', 'M R', False, 'HA2', 'M', 'Y M R', False)
    S('cmEndB', 'Unmarked: to the comparison.', [Y], 'CMm', 'M Y', '', False, 'HA2', 'M', 'Y', False)
    for x in '01':
        y = '1' if x == '0' else '0'
        S('haCol' + x, 'The parent\'s next column.', [L, X, R],
          'HAm', 'L', '0 %s X M R' % x, False, 'HBf' + x, 'L 1 %s X M' % x, 'R', False)
        S('hbSame' + x, 'Row `i`\'s next column: equal.', [Y, R],
          'HBm' + x, 'M Y', '0 %s R' % x, False, 'HA2', 'M', 'Y 1 %s R' % x, False)
        S('hbDiff' + x, 'Row `i`\'s next column: different.', [L, W, R],
          'HBm' + x, 'L M 1 W', '0 %s R' % y, False, 'DIm', 'L M 1', 'W 1 %s R' % y, False)
    S('haDone', 'Every column compared.', [Y, R], 'HAm', 'M Y', 'M R', False, 'FN2', 'M', 'Y M R', False)
    S('diSkip', 'A unit of `d`.', [L, R], 'DIm', 'L', '?m ?v 1 ?e ?r R', False, 'DIm', 'L ?m ?v 1 ?e ?r', 'R', False)
    S('diSet', '`d` one more.', [Y, R], 'DIm', 'M Y', '?m ?v 0 R', False, 'HA2', 'M', 'Y ?m ?v 1 R', False)
    S('fnHit', 'The parent unflagged.', [L, R], 'FNf', 'L', '1 R', False, 'FPm', 'L 0', 'R', False)
    S('fpEnd', 'The parent unmarked.', [L, R], 'FPm', 'L', 'M R', False, 'FNg', 'L M', 'R', False)
    S('fgHit', 'Row `i` unflagged.', [L, R], 'FNg', 'L', '1 R', False, 'FQm', 'L 0', 'R', False)
    S('fqNext', 'The next row.', [L, R], 'FQm', 'L', 'M R', False, 'DLa', 'L M', 'R', False)
    S('fqEnd', 'Every row: the sweep.', [Y], 'FQm', 'M Y', '', False, 'SWn', 'M', 'Y', False)
    # ---- the next labeling -------------------------------------------------------------------------
    S('nlF', 'The row\'s flag.', [L, R], 'NLf', 'L', '?f R', False, 'NLm', 'L ?f', 'R', False)
    S('nlSkip', 'A unit of `v`.', [L, R], 'NLm', 'L', '?m 1 ?d ?e ?r R', False, 'NLm', 'L ?m 1 ?d ?e ?r', 'R', False)
    S('nlInc', '`v` one more: the next candidate.', [T, Y, R],
      'NLm', 'T M Y', '?m 0 R', False, 'CAn', 'T>B M', 'Y ?m 1 R', False)
    S('nlFullM', '`v` full.', [L, W, R], 'NLm', 'L M W', 'M R', False, 'NZf', 'L M', 'W M R', False)
    S('nlFullB', '`v` full (the last row).', [L, W], 'NLm', 'L M W', '', False, 'NZf', 'L M', 'W', False)
    S('nzF', 'The row\'s flag.', [L, R], 'NZf', 'L', '?f R', False, 'NZ0m', 'L ?f', 'R', False)
    S('nz0', 'The first group, `v := 0` (row `i ≥ 1`).', [L, R],
      'NZ0m', 'L', '?m ?v ?d 1 ?r R', False, 'NZm', 'L ?m 0 ?d 1 ?r', 'R', False)
    S('nzHalt', 'Row 0 overflows: the halt.', [L, R],
      'NZ0m', 'L', '?m ?v ?d 0 R', False, 'NZ0e', 'L ?m 0 ?d', '0 R', False)
    S('nzG', 'A group, `v := 0`.', [L, R], 'NZm', 'L', G5 + ' R', False, 'NZm', 'L ?m 0 ?d ?e ?r', 'R', False)
    S('nzEndM', 'Zeroed: the carry into the row above.', [L, W2, W, R],
      'NZm', 'L M W2 M W', 'M R', False, 'NLf', 'L M', 'W2 M W M R', False)
    S('nzEndB', 'Zeroed: the carry into the row above.', [L, W2, W],
      'NZm', 'L M W2 M W', '', False, 'NLf', 'L M', 'W2 M W', False)
    # ---- the next tree -----------------------------------------------------------------------------
    S('grN', 'Past `n`.', [L, k, R], 'GRn', 'L', 'k>1 M R', False, 'GRf', 'L k>1 M', 'R', False)
    S('grF', 'The row\'s flag.', [L, R], 'GRf', 'L', '?f R', False, 'GRm', 'L ?f', 'R', False)
    S('grG', 'A group, `v := 0`.', [L, R], 'GRm', 'L', G5 + ' R', False, 'GRm', 'L ?m 0 ?d ?e ?r', 'R', False)
    S('grM', 'The next row.', [L, R], 'GRm', 'L', 'M R', False, 'GRf', 'L M', 'R', False)
    S('grEnd', 'To the last row.', [L, W], 'GRm', 'L M W', '', False, 'TIf', 'L M', 'W', False)
    S('tiF', 'The row\'s flag.', [L, R], 'TIf', 'L', '?f R', False, 'TIm', 'L ?f', 'R', False)
    S('tiSkip', 'A unit of `r`.', [L, R], 'TIm', 'L', '?m ?v ?d 1 1 R', False, 'TIm', 'L ?m ?v ?d 1 1', 'R', False)
    S('tiInc', '`r` one more: the next candidate.', [T, Y, R],
      'TIm', 'T M Y', '?m ?v ?d 1 0 R', False, 'CAn', 'T>B M', 'Y ?m ?v ?d 1 1 R', False)
    S('tiOv', '`r = e`.', [L, W, R],
      'TIm', 'L M W', '?m ?v ?d 0 0 R', False, 'TRf', 'L M', 'W ?m ?v ?d 0 0 R', False)
    S('tiFullM', '`r` full.', [L, W, R], 'TIm', 'L M W', 'M R', False, 'TRf', 'L M', 'W M R', False)
    S('tiFullB', '`r` full (the last row).', [L, W], 'TIm', 'L M W', '', False, 'TRf', 'L M', 'W', False)
    S('trF', 'The row\'s flag.', [L, R], 'TRf', 'L', '?f R', False, 'TR0m', 'L ?f', 'R', False)
    S('tr0', 'The first group, `r := 1` (row `i ≥ 1`).', [L, R],
      'TR0m', 'L', '?m ?v ?d 1 ?r R', False, 'TRm', 'L ?m ?v ?d 1 1', 'R', False)
    S('trSU', 'Row 0: every tree done, `n += 1`, the rows erased.', [k, Y],
      'TR0m', 'M k>1 M ?f', '?m ?v ?d 0 Y', False, 'BA', 'M k>1 1', '', False)
    S('trG', 'A group, `r := 0`.', [L, R], 'TRm', 'L', G5 + ' R', False, 'TRm', 'L ?m ?v ?d ?e 0', 'R', False)
    S('trEndM', 'Reset: the carry into the row above.', [L, W2, W, R],
      'TRm', 'L M W2 M W', 'M R', False, 'TIf', 'L M', 'W2 M W M R', False)
    S('trEndB', 'Reset: the carry into the row above.', [L, W2, W],
      'TRm', 'L M W2 M W', '', False, 'TIf', 'L M', 'W2 M W', False)


HEAD = """module

public import ZP.Cryptid.SegBase
public import ZP.Cryptid.LogicGraceful

@[expose] public section

/-! Generated by `formal/scripts/gen_graceful.py`; do not edit. The segments of the graceful tree
logical machine `gracefulLogic` (`ZP/Cryptid/Graceful.lean` puts them together). -/

namespace ZP.GT

open ZP.Cry

abbrev LL : LTM := gracefulLogic

/-- A bit cell: `true` is `1`, `false` is `0`. -/
def cv : Bool → Nat
  | true => 3
  | false => 2

"""

if __name__ == '__main__':
    gen()
    K.write('GracefulSeg.lean', HEAD, 'ZP.GT')
