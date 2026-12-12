"""Beep-transition versions of the beep-state machines (`machines/*_native.*`).

A beep-state machine beeps whenever it is in its beep state; a beep-transition machine beeps whenever
it runs one marked instruction (state q reading b).  `formal/ZP/BeepTr.lean` turns one into the other
from three table facts:

* the beep state's other instruction halts: mark the defined one (same beep times);
* one instruction enters the beep state: mark it (each beep one step earlier);
* with the marked instruction no longer a whole state, two states whose defined instructions agree
  can merge (`Refines`): the smaller table runs in lockstep with the original while it never halts.

    python3 cryptids/beeptr.py check            the facts above for every beep-state table
    python3 cryptids/beeptr.py build NAME       write machines/NAME_tr_native.* (merged, if it helps)
    python3 cryptids/beeptr.py verify NAME [steps]
"""
import hashlib
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
MACH = os.path.join(HERE, '..', 'machines')

# name: (machine file, merges (kept, dropped), marked events)
# A marked event is ('entry', q, b) -- the unique instruction entering the beep (boop) state -- or
# ('state', P, b) -- the beep state's defined instruction (its other one halts).
SPECS = {
    'mersenne': ('mersenne_native', [(8, 10)], {'beep': ('entry', 9, 0)}),
    'twinprime': ('twinprime_native', [(3, 5)], {'beep': ('entry', 4, 0)}),
    'singmaster': ('singmaster_native', [(39, 7)], {'beep': ('entry', 122, 0)}),
    'abc': ('abc_native', [(158, 2), (337, 3)], {'beep': ('entry', 290, 1), 'boop': ('entry', 288, 0)}),
}


def load(name):
    lines = open(os.path.join(MACH, name + '.tbl')).read().split('\n')
    n = int(lines[0].split()[0])
    rows = [list(map(int, lines[1 + q].split())) for q in range(n)]
    meta = json.load(open(os.path.join(MACH, name + '.json')))
    return rows, meta


def slot(rows, q, b):
    w, d, nx = rows[q][3 * b:3 * b + 3]
    return None if nx < 0 else (w, d, nx)


def entries(rows, p):
    return [(q, b) for q in range(len(rows)) for b in (0, 1) if (slot(rows, q, b) or (0, 0, -1))[2] == p]


def merge(rows, pairs):
    """Merge each (kept, dropped): the kept state takes the dropped one's defined instructions where
    its own are undefined (they must agree where both are defined).  Returns (rows', f)."""
    n = len(rows)
    rep = list(range(n))
    for a, b in pairs:
        rep[b] = a
    keep = [q for q in range(n) if rep[q] == q]
    new = {q: i for i, q in enumerate(keep)}
    f = [new[rep[q]] for q in range(n)]
    assert f[0] == 0
    out = []
    for q in keep:
        r = []
        for b in (0, 1):
            acts = {slot(rows, p, b) for p in range(n) if rep[p] == q} - {None}
            assert len({(w, d, f[nx]) for w, d, nx in acts}) <= 1, (q, b, acts)
            a = next(iter(acts), None)
            r += [0, 0, -1] if a is None else [a[0], a[1], f[a[2]]]
        out.append(r)
    return out, f


def run(rows, steps, marks):
    """Event times of each marked instruction ((q, b) pairs) and of each state in `marks`."""
    tape = bytearray(2 * steps + 10)
    h, q = steps + 5, 0
    ev = {m: [] for m in marks}
    for k in range(steps):
        s = tape[h]
        for m in marks:
            if (isinstance(m, tuple) and m == (q, s)) or m == q:
                ev[m].append(k)
        a = slot(rows, q, s)
        if a is None:
            return ev, k
        tape[h] = a[0]
        h += 1 if a[1] else -1
        q = a[2]
    return ev, None


def check():
    for f in sorted(os.listdir(MACH)):
        if not f.endswith('_native.json'):
            continue
        name = f[:-5]
        rows, meta = load(name)
        evs = [(k, meta[k]) for k in ('beep', 'boop') if k in meta and meta[k] >= 0]
        if not evs:
            continue
        for k, p in evs:
            halt = [b for b in (0, 1) if slot(rows, p, b) is None]
            print(f'{name:20s} {k} {p:3d}  other-halts {halt!s:6s} entries {entries(rows, p)}')


def text(rows):
    def a(r, b):
        w, d, nx = r[3 * b:3 * b + 3]
        return '---' if nx < 0 else f'{w}{"R" if d else "L"}{nx}'
    def L(r, b):
        w, d, nx = r[3 * b:3 * b + 3]
        return '---' if nx < 0 else f'{w}{"R" if d else "L"}{chr(65 + nx)}'
    txt = '_'.join(a(r, 0) + ',' + a(r, 1) for r in rows)
    std = '_'.join(L(r, 0) + L(r, 1) for r in rows) if len(rows) <= 26 else ''
    return txt, std


def build(name):
    src, pairs, marks = SPECS[name]
    rows, meta = load(src)
    new, f = merge(rows, pairs)
    tr = {k: [f[q], b] for k, (_, q, b) in marks.items()}
    txt, std = text(new)
    out = src.replace('_native', '_tr_native')
    m = {'name': out, 'states': len(new), 'start': 0,
         'beep_transition': tr['beep']}
    if 'boop' in tr:
        m['boop_transition'] = tr['boop']
    m.update({'sha256': hashlib.sha256(txt.encode()).hexdigest(),
              'from': src, 'merged': [[a, b] for a, b in pairs], 'state_map': f,
              'format': "states '_'-separated; state = 'w0M0n0,w1M1n1'; '---' halt/undefined; start = 0; "
                        "beep_transition = [state, read bit]",
              'standard_text': std, 'property': meta.get('property', '') +
              ' (beep-transition version: the marked instruction instead of the beep state)'})
    m = {k: v for k, v in m.items() if v != ''}
    header = f'{len(new)} {tr["beep"][0]}'
    open(os.path.join(MACH, out + '.txt'), 'w').write(txt + '\n')
    open(os.path.join(MACH, out + '.tbl'), 'w').write(
        '\n'.join([header] + [' '.join(map(str, r)) for r in new]) + '\n')
    open(os.path.join(MACH, out + '.json'), 'w').write(json.dumps(m, indent=1) + '\n')
    print(out, len(rows), '->', len(new), tr)


def verify(name, steps=5_000_000):
    """The marked instructions of the new table fire exactly one step before the old table enters its
    beep (boop) state, and both tables agree step by step (under the state map)."""
    src, pairs, marks = SPECS[name]
    rows, meta = load(src)
    new, _ = merge(rows, pairs)
    m2 = json.load(open(os.path.join(MACH, src.replace('_native', '_tr_native') + '.json')))
    ok = True
    for k in marks:
        p = meta[k]
        q, b = m2[k + '_transition']
        e1, h1 = run(rows, steps, [p])
        e2, h2 = run(new, steps, [(q, b)])
        t1, t2 = e1[p], [t + 1 for t in e2[(q, b)]]
        t2 = [t for t in t2 if t < steps]
        same = t1 == t2 and h1 == h2
        ok &= same
        print(name, k, 'events', len(t1), 'agree' if same else 'DIFFER', 'halted' if h1 is not None else '')
    return ok


if __name__ == '__main__':
    what = sys.argv[1]
    if what == 'check':
        check()
    elif what == 'build':
        build(sys.argv[2])
    else:
        sys.exit(0 if verify(sys.argv[2], *map(int, sys.argv[3:4])) else 1)
