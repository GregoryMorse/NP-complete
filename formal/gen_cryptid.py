#!/usr/bin/env python3
"""Generate a BB cryptid's 4-symbol logical machine, formal/ZP/Cryptid/Logic<X>.lean
(python3 formal/gen_cryptid.py NAME|all), and the compilation certificate for its committed table
with the reduction `ZC.Halts ZC.xMachine ↔ ¬ P` to two facts about the logical machine,
formal/ZP/Cryptid/Cert<X>.lean (python3 formal/gen_cryptid.py cert NAME|all).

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
    'singmaster': ('singmaster', 'singmaster', 'Singmaster'),
    'abc': ('abc', 'abc', 'ABC'),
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


def run_gadget(tab, e, hd, sym, stop, nb=(0, 0, 0, 0)):
    """Table steps from (e, cell hd) of a pair holding `sym`, neighbour bits `nb` (two cells on each
    side: the window of ZP/Compile.lean's `checkOne`), until `stop(st, h, tape)`; returns
    (steps, st, h, tape) or (steps, None, ...) on a halt."""
    tape = {-2: nb[0], -1: nb[1], 0: ENC[sym][0], 1: ENC[sym][1], 2: nb[2], 3: nb[3]}
    st, h = e, hd
    for k in range(0, 24):
        if stop(st, h, tape) and k > 0:
            return k, st, h, tape
        b = tape.get(h)
        assert b is not None, 'gadget leaves its window'
        tr = tab[st][b]
        if tr is None:
            return k, None, h, tape
        tape[h] = tr[0]
        h += 1 if tr[1] == 'R' else -1
        st = tr[2]
    raise AssertionError('gadget too long')


NBS = [(a, b, c, d) for a in (0, 1) for b in (0, 1) for c in (0, 1) for d in (0, 1)]


def run_all(tab, e, hd, sym, stop):
    """`run_gadget` under every neighbour content; the step count must not depend on it."""
    rs = [run_gadget(tab, e, hd, sym, stop, nb) for nb in NBS]
    return rs


def chunked(ident, typ, items, k=32):
    out = []
    ch = [items[i:i + k] for i in range(0, len(items), k)]
    for c, part in enumerate(ch):
        out.append(f'def {ident}{c} : List {typ} :=\n  [' + ',\n   '.join(part) + ']\n')
    out.append(f'def {ident} : List {typ} :=\n  ' + ' ++\n  '.join(f'{ident}{c}' for c in range(len(ch))) + '\n')
    return out


def logical(name):
    """The logical machine: (g, halts, qs, num, rows, halt list)."""
    gs = CRYPTIDS[name][0]
    g, halts, _, _ = golfsearch.load(gs)
    qs = [g.start] + sorted(({q for q, _ in g.d} | {q for q, _ in halts}) - {g.start})
    num = {q: i for i, q in enumerate(qs)}
    rows, hl = [], []
    for q in qs:
        r = []
        for c in 'BM01':
            tr = g.d.get((q, c))
            if tr is None:
                r.append(0)
                if (q, c) in halts:
                    hl.append((num[q], SYM[c]))
                continue
            w, d, nx = tr
            w = c if w == '.' else w
            r.append(1 + SYM[w] + 4 * (d == 'R') + 8 * num[nx])
        rows.append(r)
    return g, halts, qs, num, rows, hl


def gen_logic(name):
    gs, I, suf = CRYPTIDS[name]
    g, halts, qs, num, rows, hl = logical(name)
    n = len(qs)
    body = chunked(f'{I}LogicRows', '(List Nat)', ['[' + ', '.join(map(str, r)) + ']' for r in rows])
    if getattr(g, 'beep', None):
        body.append(f'/-- `cryptids/{golfsearch.SPECS[gs][0]}.py` ({n} states; beep state `{g.beep}`). -/')
        body.append(f'def {I}Logic : LTM := ⟨{I}LogicRows, {num[g.beep]}⟩\n')
        boop = golfsearch.load(gs)[3]
        if boop:
            body.append(f'/-- The same machine with its boop state `{boop}` as the beep state. -/')
            body.append(f'def {I}LogicB : LTM := ⟨{I}LogicRows, {num[boop]}⟩\n')
    else:
        body.append(f'/-- `cryptids/{golfsearch.SPECS[gs][0]}.py` ({n} states; no beep state). -/')
        body.append(f'def {I}Logic : LTM := ⟨{I}LogicRows, {n}⟩\n')
    body.append('/-- The specified halts `(state, symbol)`. -/')
    body.append(f'def {I}Halt : List (Nat × Nat) :=\n  [' + ', '.join(f'({a}, {b})' for a, b in hl) + ']\n')
    body.append(f'-- State numbers of `{I}Logic`, by their names in `cryptids/{golfsearch.SPECS[gs][0]}.py`.')
    body.append(f'namespace Q{suf}\n' + ''.join(f'def «{q}» : Nat := {num[q]}\n' for q in qs) + f'end Q{suf}\n')
    write(f'Logic{suf}.lean', 'ZP.LTM', name, None, body)
    print(name, n, 'logical states,', len(hl), 'specified halts')


def gen_cert(name):
    gs, I, suf = CRYPTIDS[name]
    g, halts, qs, num, rows, hl = logical(name)
    _, _, beep, boop = golfsearch.load(gs)
    n = len(qs)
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
    entry = [cls[f'P/{q}'] for q in qs]
    sides = [sd.get(q, 0) for q in qs]
    glen = []
    for q in qs:
        gl = []
        for c in 'BM01':
            tr = g.d.get((q, c))
            if tr is None:
                if (q, c) in halts:
                    rs = run_all(tab, entry[num[q]], sides[num[q]], SYM[c], lambda *a: False)
                    assert all(st is None for _, st, _, _ in rs)
                    gl.append(max(k for k, _, _, _ in rs) + 1)
                else:
                    gl.append(0)
                continue
            w, d, nx = tr
            w = c if w == '.' else w
            target = (2 if d == 'R' else -2) + sd[nx]
            rs = run_all(tab, entry[num[q]], sides[num[q]], SYM[c],
                         lambda st, h, tp: st == entry[num[nx]] and h == target)
            for nb, (k, st, h, tape) in zip(NBS, rs):
                assert st is not None and (tape[0], tape[1]) == ENC[SYM[w]], (q, c)
                assert (tape[-2], tape[-1], tape[2], tape[3]) == nb, (q, c, 'neighbour changed')
            assert len({r[0] for r in rs}) == 1, (q, c, 'length depends on the neighbours')
            gl.append(rs[0][0])
        glen.append('[' + ', '.join(map(str, gl)) + ']')
    cb = []
    cb.append(f'def {I}Entry : List Nat :=\n  [' + ', '.join(map(str, entry)) + ']\n')
    cb.append(f'def {I}Side : List Nat :=\n  [' + ', '.join(map(str, sides)) + ']\n')
    cb += chunked(f'{I}Glen', '(List Nat)', glen)
    variants = [('', f'ZC.{I}Machine.toZP', f'{I}Logic')]
    if boop:
        variants.append(('B', f'⟨ZC.{I}Machine.table, ZC.{I}Boop⟩', f'{I}LogicB'))
    chunks = [(a, min(32, n - a)) for a in range(0, n, 32)]
    def chk_lines(i, ind):
        a, k = chunks[i]
        ex = f'exact Cert.allFrom_spec _ _ {a} q {I}{V}Chk{i} (by omega) (by omega)'
        if i == len(chunks) - 1:
            return [ind + ex]
        rest = chk_lines(i + 1, ind + '  ')
        rest[0] = ind + '· ' + rest[0].lstrip()
        return [ind + f'by_cases h{i} : q < {a + k}', ind + '· ' + ex] + rest
    for V, Tx, Lx in variants:
        cb.append(f'def {I}Cert{V} : Cert := ⟨{Lx}, {Tx}, {I}Entry, {I}Side, {I}Glen⟩\n')
        for i, (a, k) in enumerate(chunks):
            cb.append(f'theorem {I}{V}Chk{i} : Cert.allFrom {a} {k} (Cert.checkQ {I}Cert{V}) = true := by decide +kernel')
        if V == '':
            cb.append(f'\ntheorem {I}Logic_len : {I}Logic.table.length = {n} := by decide +kernel\n')
        cb.append(f'def {I}BeepOK{V} : Bool :=\n  Cert.allFrom 0 {n} fun q =>\n'
                    f'    decide ((Cert.cEntry {I}Cert{V} q = {I}Cert{V}.T.beep) ↔ (q = {Lx}.beep))\n')
        cb.append(f'theorem {I}BeepOK{V}_true : {I}BeepOK{V} = true := by decide +kernel\n')
        if V == '':
            cb.append(f'theorem {I}HaltOK : ({I}Halt.all fun p => Cert.checkHalt {I}Cert p.1 p.2) = true := by\n'
                        f'  decide +kernel\n')
        chk_txt = '\n'.join(chk_lines(0, '    '))
        cb.append(f'''theorem {I}Cert{V}_ok : {I}Cert{V}.OK where
  chk q hq := by
    have hq' : q < {n} := by
      have : {I}Cert{V}.L.table.length = {n} := {I}Logic_len
      omega
{chk_txt}
  beep q hq := by
    have hq' : q < {n} := by
      have : {I}Cert{V}.L.table.length = {n} := {I}Logic_len
      omega
    exact of_decide_eq_true (Cert.allFrom_spec _ _ 0 q {I}BeepOK{V}_true (by omega) (by omega))
  e0 := by decide +kernel
  s0 := by decide +kernel
''')
    cb.append(f'''/-- The table halts iff `P` fails, given that the logical machine runs forever under `P` and
otherwise reaches one of its specified halts. -/
theorem {I}_halts_iff (P : Prop) (hrun : P → ∀ k, ∃ c, {I}Logic.conf k = some c)
    (hhalt : ¬ P → ∃ k c, {I}Logic.conf k = some c ∧ (c.q, c.tape c.head) ∈ {I}Halt) :
    ZC.Halts ZC.{I}Machine ↔ ¬ P :=
  (ZC.halts_iff _).trans (Cert.halts_iff {I}Cert_ok P {I}Halt
    (fun p hp => List.all_eq_true.1 {I}HaltOK p hp) hrun hhalt)
''')
    write(f'Cert{suf}.lean', f'ZP.Cryptid.Logic{suf}\npublic import ZP.Cryptid.Bridge', name, out, cb)
    print(name, len(tab), 'table states, max gadget', max(max(map(int, x[1:-1].split(', '))) for x in glen))


def write(fname, imports, name, out, body):
    src = f'`cryptids/{golfsearch.SPECS[CRYPTIDS[name][0]][0]}.py`' + (f' and `machines/{out}.tbl`' if out else '')
    text = (f'module\n\npublic import {imports}\n\n@[expose] public section\n\n'
            f'/-! Generated by `formal/gen_cryptid.py{" cert" if out else ""} {name}` from {src}; do not edit. -/'
            '\n\nnamespace ZP\n\n' + '\n'.join(body) + '\nend ZP\n')
    open(os.path.join(ROOT, 'formal', 'ZP', 'Cryptid', fname), 'w').write(text)


if __name__ == '__main__':
    args = sys.argv[1:]
    cert = args[:1] == ['cert']
    for nm in (CRYPTIDS if args[cert:] == ['all'] else args[cert:]):
        (gen_cert if cert else gen_logic)(nm)
