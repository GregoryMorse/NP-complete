#!/usr/bin/env python3
"""Generate formal/ZP/Cryptid/Logic<X>.lean: a BB cryptid's 4-symbol logical machine, its
compilation certificate for the committed table, and the reduction
`ZC.Halts ZC.xMachine ↔ ¬ P` to two facts about the logical machine
(python3 formal/gen_cryptid.py NAME, or `all`).

The logical machine is `cryptids/<module>.py`, numbered with the start first and the others in
sorted order; symbols B = 0, M = 1, '0' = 2, '1' = 3 (gen_logic.py). The certificate's entry map is
recovered by following the compiled machine (`compile42.compile_sides` with the sides stored in
`machines/<x>.json`, default sides if none) and the committed table in step from their starts:
golfing only merges states, so the compiled machine's defined transitions are the table's.
Specified halts are undefined logical transitions; for each the kernel checks (`checkHalt`) that
the table halts inside the gadget's window.
"""
import json
import os
import sys

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
sys.path[:0] = [os.path.join(ROOT, 'cryptids'), os.path.join(ROOT, 'native')]
import compile42  # noqa: E402
import golfsearch  # noqa: E402
from tm import HALT  # noqa: E402

SYM = {'B': 0, 'M': 1, '0': 2, '1': 3}
ENC = {0: (0, 0), 1: (0, 1), 2: (1, 0), 3: (1, 1)}

# name: (golfsearch name, Lean identifier, file suffix)
CRYPTIDS = {
    'cuboid': ('cuboid', 'cuboid', 'Cuboid'),
    'gilbreath': ('gilbreath', 'gilbreath', 'Gilbreath'),
    'erdosmoser': ('erdosmoser', 'erdosMoser', 'ErdosMoser'),
    'lychrel': ('lychrel', 'lychrel', 'Lychrel'),
    'erdosstraus': ('erdosstraus', 'erdosStraus', 'ErdosStraus'),
    'beal': ('beal', 'beal', 'Beal'),
    'hadamard': ('hadamard', 'hadamard', 'Hadamard'),
    'graceful': ('graceful', 'graceful', 'Graceful'),
}


def read_tbl(out):
    lines = open(os.path.join(ROOT, 'machines', out + '.tbl')).read().split('\n')
    n, _ = map(int, lines[0].split())
    tab = []
    for q in range(n):
        f = list(map(int, lines[1 + q].split()))
        tab.append([None if f[3 * a + 2] < 0 else (f[3 * a], 'R' if f[3 * a + 1] else 'L', f[3 * a + 2])
                    for a in (0, 1)])
    return tab


def recover(T, start, tab):
    """Compiled state name -> table state, following defined transitions from the starts."""
    cls, stack = {start: 0}, [start]
    while stack:
        x = stack.pop()
        for a in (0, 1):
            tr = T[x][a]
            if tr is None:
                continue
            ft = tab[cls[x]][a]
            if tr == HALT:
                assert ft is None, (x, a, ft)
                continue
            assert ft is not None and ft[0] == tr[0] and ft[1] == tr[1], (x, a, tr, ft)
            if tr[2] in cls:
                assert cls[tr[2]] == ft[2], (x, a)
            else:
                cls[tr[2]] = ft[2]
                stack.append(tr[2])
    return cls


def run_gadget(tab, e, hd, sym, stop):
    """Table steps from (e, cell hd) of a pair holding `sym`, with unknown neighbours, until
    `stop(st, h, tape)`; returns (steps, st, h, tape) or (steps, None, ...) on a halt."""
    tape = {0: ENC[sym][0], 1: ENC[sym][1]}
    st, h = e, hd
    for k in range(0, 24):
        if stop(st, h, tape) and k > 0:
            return k, st, h, tape
        b = tape.get(h)
        assert b is not None, 'gadget reads a neighbour cell'
        tr = tab[st][b]
        if tr is None:
            return k, None, h, tape
        tape[h] = tr[0]
        h += 1 if tr[1] == 'R' else -1
        st = tr[2]
    raise AssertionError('gadget too long')


def chunked(ident, typ, items, k=32):
    out = []
    ch = [items[i:i + k] for i in range(0, len(items), k)]
    for c, part in enumerate(ch):
        out.append(f'def {ident}{c} : List {typ} :=\n  [' + ',\n   '.join(part) + ']\n')
    out.append(f'def {ident} : List {typ} :=\n  ' + ' ++\n  '.join(f'{ident}{c}' for c in range(len(ch))) + '\n')
    return out


def gen(name):
    gs, ident, suf = CRYPTIDS[name]
    g, halts, beep, boop = golfsearch.load(gs)
    out = golfsearch.SPECS[gs][2]
    meta = json.load(open(os.path.join(ROOT, 'machines', out + '.json')))
    tab = read_tbl(out)
    for side in (meta.get('sides'), golfsearch.saved_sides(gs), None):
        T, start, _, _ = compile42.compile_sides(g, halts=halts, beep=beep, boop=boop, side=side)
        try:
            cls = recover(T, start, tab)
            break
        except (AssertionError, KeyError):
            continue
    else:
        raise AssertionError(f'{name}: no side choice compiles to machines/{out}.tbl')
    import copy
    import compile2
    mm = copy.deepcopy(g)
    for (q, s) in halts:
        mm.d[(q, s)] = (s, 'R', compile42.HSINK)
    mm.d[(compile42.HSINK, 'B')] = ('B', 'R', compile42.HSINK)
    mm.beep = g.start
    sd = compile2.default_sides(mm)
    if side:
        sd.update(side)
    sd[g.start] = 0
    qs = [g.start] + sorted({q for q, _ in g.d} - {g.start} | {q for q, _ in halts} - {g.start})
    num = {q: i for i, q in enumerate(qs)}
    n = len(qs)
    entry = [cls[f'P/{q}'] for q in qs]
    sides = [sd.get(q, 0) for q in qs]
    rows, glen, hl = [], [], []
    for q in qs:
        r, gl = [], []
        for c in 'BM01':
            tr = g.d.get((q, c))
            if tr is None:
                r.append(0)
                if (q, c) in halts:
                    k, st, _, _ = run_gadget(tab, entry[num[q]], sides[num[q]], SYM[c], lambda *a: False)
                    assert st is None
                    gl.append(k + 1)
                    hl.append(f'({num[q]}, {SYM[c]})')
                else:
                    gl.append(0)
                continue
            w, d, nx = tr
            w = c if w == '.' else w
            r.append(1 + SYM[w] + 4 * (d == 'R') + 8 * num[nx])
            target = (2 if d == 'R' else -2) + sd[nx]
            k, st, h, tape = run_gadget(tab, entry[num[q]], sides[num[q]], SYM[c],
                                        lambda st, h, tp: st == entry[num[nx]] and h == target)
            assert st is not None and (tape[0], tape[1]) == ENC[SYM[w]], (q, c)
            gl.append(k)
        rows.append('[' + ', '.join(map(str, r)) + ']')
        glen.append('[' + ', '.join(map(str, gl)) + ']')
    I = ident
    body = []
    body += chunked(f'{I}LogicRows', '(List Nat)', rows)
    body.append(f'/-- `cryptids/{golfsearch.SPECS[gs][0]}.py` ({n} states; no beep state). -/')
    body.append(f'def {I}Logic : LTM := ⟨{I}LogicRows, {n}⟩\n')
    body.append(f'def {I}Entry : List Nat :=\n  [' + ', '.join(map(str, entry)) + ']\n')
    body.append(f'def {I}Side : List Nat :=\n  [' + ', '.join(map(str, sides)) + ']\n')
    body += chunked(f'{I}Glen', '(List Nat)', glen)
    body.append('/-- The specified halts `(state, symbol)`. -/')
    body.append(f'def {I}Halt : List (Nat × Nat) :=\n  [' + ', '.join(hl) + ']\n')
    body.append(f'def {I}Cert : Cert := ⟨{I}Logic, ZC.{I}Machine.toZP, {I}Entry, {I}Side, {I}Glen⟩\n')
    chunks = [(a, min(32, n - a)) for a in range(0, n, 32)]
    for i, (a, k) in enumerate(chunks):
        body.append(f'theorem {I}Chk{i} : Cert.allFrom {a} {k} (Cert.checkQ {I}Cert) = true := by decide +kernel')
    body.append(f'\ntheorem {I}Logic_len : {I}Logic.table.length = {n} := by decide +kernel\n')
    body.append(f'def {I}BeepOK : Bool :=\n  Cert.allFrom 0 {n} fun q =>\n'
                f'    decide ((Cert.cEntry {I}Cert q = {I}Cert.T.beep) ↔ (q = {I}Logic.beep))\n')
    body.append(f'theorem {I}BeepOK_true : {I}BeepOK = true := by decide +kernel\n')
    body.append(f'theorem {I}HaltOK : ({I}Halt.all fun p => Cert.checkHalt {I}Cert p.1 p.2) = true := by\n'
                f'  decide +kernel\n')
    def chk_lines(i, ind):
        a, k = chunks[i]
        ex = f'exact Cert.allFrom_spec _ _ {a} q {I}Chk{i} (by omega) (by omega)'
        if i == len(chunks) - 1:
            return [ind + ex]
        rest = chk_lines(i + 1, ind + '  ')
        rest[0] = ind + '· ' + rest[0].lstrip()
        return [ind + f'by_cases h{i} : q < {a + k}', ind + '· ' + ex] + rest
    chk_txt = '\n'.join(chk_lines(0, '    '))
    body.append(f'''theorem {I}Cert_ok : {I}Cert.OK where
  chk q hq := by
    have hq' : q < {n} := by
      have : {I}Cert.L.table.length = {n} := {I}Logic_len
      omega
{chk_txt}
  beep q hq := by
    have hq' : q < {n} := by
      have : {I}Cert.L.table.length = {n} := {I}Logic_len
      omega
    exact of_decide_eq_true (Cert.allFrom_spec _ _ 0 q {I}BeepOK_true (by omega) (by omega))
  e0 := by decide +kernel
  s0 := by decide +kernel

/-- The table halts iff `P` fails, given that the logical machine runs forever under `P` and
otherwise reaches one of its specified halts. -/
theorem {I}_halts_iff (P : Prop) (hrun : P → ∀ k, ∃ c, {I}Logic.conf k = some c)
    (hhalt : ¬ P → ∃ k c, {I}Logic.conf k = some c ∧ (c.q, c.tape c.head) ∈ {I}Halt) :
    ZC.Halts ZC.{I}Machine ↔ ¬ P :=
  (ZC.halts_iff _).trans (Cert.halts_iff {I}Cert_ok P {I}Halt
    (fun p hp => List.all_eq_true.1 {I}HaltOK p hp) hrun hhalt)
''')
    body.append(f'-- State numbers of `{I}Logic`, by their names in `cryptids/{golfsearch.SPECS[gs][0]}.py`.')
    body.append(f'namespace Q{suf}\n' + ''.join(f'def «{q}» : Nat := {num[q]}\n' for q in qs) + f'end Q{suf}\n')
    text = ('module\n\npublic import ZP.Cryptid.Bridge\n\n@[expose] public section\n\n'
            f'/-! Generated by `formal/gen_cryptid.py {name}` from `cryptids/{golfsearch.SPECS[gs][0]}.py` and '
            f'`machines/{out}.tbl`; do not edit. -/\n\nnamespace ZP\n\n' + '\n'.join(body) + '\nend ZP\n')
    path = os.path.join(ROOT, 'formal', 'ZP', 'Cryptid', f'Logic{suf}.lean')
    open(path, 'w').write(text)
    print(path, n, 'logical states,', len(tab), 'table states,', len(hl), 'halts, max gadget',
          max(max(map(int, x[1:-1].split(', '))) for x in glen))


if __name__ == '__main__':
    for nm in (CRYPTIDS if sys.argv[1] == 'all' else sys.argv[1:]):
        gen(nm)
