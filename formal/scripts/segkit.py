"""Shared machinery of the segment generators (scripts/gen_lychrel.py, scripts/gen_cuboid.py, ...):
each segment is one `check..` call of ZP/SymExec.lean, with the fuel found by the Python mirror
scripts/symexec.py.  Call `init` before anything else.

Tokens of a tape description: `B M 0 1` are the symbols (B = 0, M = 1, '0' = 2, '1' = 3); a variable
name stands for its word; `v>c` (c one of `B M 0 1`) for the word with every symbol replaced by c.
Variables: (name, set, Lean expression of the word, hypothesis proving it lies in the set).
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sx = None
Q = {}
QNS = ''


def init(suffix, ident):
    """Load `ZP/Cryptid/Logic<suffix>.lean` (rows `<ident>Logic`, state names `Q<suffix>`)."""
    global sx, Q, QNS
    os.environ.update(LOGIC='Cryptid/Logic' + suffix, ROWS=ident + 'Logic', LOGICID=ident)
    sys.path.insert(0, HERE)
    import symexec
    sx = symexec
    src = open(os.path.join(HERE, '..', 'ZP', 'Cryptid', 'Logic%s.lean' % suffix)).read()
    Q = {n: int(v) for n, v in re.findall(r'def «(\w+)» : Nat := (\d+)', src)}
    sx.Q, sx.QN = Q, {v: n for n, v in Q.items()}
    QNS = 'Q' + suffix


SYM = {'B': 0, 'M': 1, '0': 2, '1': 3}
SETS = {'S0': [0], 'S1': [1], 'S13': [1, 3], 'S12': [1, 2], 'S123': [1, 2, 3], 'S0123': [0, 1, 2, 3], 'S23': [2, 3]}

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
    s.append('    LL.Reach (%s %s.«%s» (%s) (%s))' % (hdn(dl), QNS, q, lean_expr(L, vs), lean_expr(R, vs)))
    s.append('      (%s %s.«%s» (%s) (%s)) := by' % (hdn(dl2), QNS, q2, lean_expr(L2, vs), lean_expr(R2, vs)))
    s.append('  have hV : Valid %s %s := %s' % (setl, env, valid))
    s.append('  exact %s (env := %s) (E := []) (k := %d) hV trivial' % (chk, env, k))
    s.append('    (ls := %s) (rs := %s)' % (lean_items(ls), lean_items(rs)))
    s.append('    (ls\' := %s) (rs\' := %s)' % (lean_items(ls2), lean_items(rs2)))
    s.append('    (by decide +kernel) (by osimp) (by osimp) (by osimp) (by osimp)')
    OUT.append('\n'.join(s) + '\n')
    print('%-14s k=%d' % (name, k), file=sys.stderr)


def bnd(vs):
    """Binders and hypotheses for the variables."""
    ws = [x for x in vs if x[1] != 'S0']
    ns = [x for x in vs if x[1] == 'S0']
    out = ''
    if ws:
        out += '(%s : List Nat) ' % ' '.join(x[0] for x in ws)
    if ns:
        out += '(%s : Nat) ' % ' '.join(x[0] for x in ns)
    pred = {'S123': 'W123', 'S13': 'W13', 'S12': 'W12', 'S0123': 'W0123', 'S23': 'W23'}
    out += ' '.join('(h%s : %s %s)' % (x[0], pred[x[1]], x[0]) for x in ws)
    return out.strip()


def S(name, doc, vs, q, L, R, dl, q2, L2, R2, dl2):
    seg(name, doc, bnd(vs), vs, q, L, R, dl, q2, L2, R2, dl2)


def write(fname, head, ns):
    """Write `ZP/Cryptid/<fname>`: `head`, then the segments, inside namespace `ns`."""
    out = os.path.join(HERE, '..', 'ZP', 'Cryptid', fname)
    open(out, 'w').write(head + '\n'.join(OUT) + '\nend %s\n' % ns)
