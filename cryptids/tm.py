"""Shared harness for the cryptid Turing machines (hand-designed, twin-prime style).

A machine is a dict ``T[name] = (on0, on1)`` where each entry is one of

* ``(write, move, nxt)`` with ``write`` in {0, 1}, ``move`` in {'L', 'R'}, ``nxt`` a state name
  (or the reserved name ``HALT``);
* ``HALT``                -- a *specified* halting transition (bbchallenge ``---``);
* ``None``                -- a *don't-care*: a transition the design proves is never taken.

The distinction between ``HALT`` and ``None`` matters only for golfing: both export as ``---``,
but the exact minimiser must preserve a specified halt (it is a real outcome) while it may fill a
don't-care freely.  ``run`` treats both as "stop" and reports which it was.

Halting modes:
* BB   -- plain halting: the machine stops at a ``HALT`` transition.
* BBB  -- beep / quasihalt: a designated ``beep`` state, entered only when the machine beeps;
          it quasihalts iff it beeps finitely often.
* BBBB -- beep + boop / pseudoquasihalt: designated ``beep`` and ``boop`` states; the output is the
          number of beeps between successive boops; it pseudoquasihalts iff some value recurs
          infinitely often.
"""
import hashlib
import json
import os

HALT = 'HALT'          # reserved next-state name: a specified halting transition


def run(T, start, steps, beep=None, boop=None, trace=None):
    """Simulate up to ``steps`` steps from the blank tape.

    Returns a dict with 'halted' (step index or None), 'beeps' (list of step indices),
    'boops' (list of step indices) and 'steps' (number executed).  ``trace(step, q, tape, h)``,
    if given, is called before each step (q is the current state).
    """
    tape, h, q = {}, 0, start
    beeps, boops = [], []
    for n in range(steps):
        if trace is not None:
            trace(n, q, tape, h)
        if q == beep:
            beeps.append(n)
        if q == boop:
            boops.append(n)
        act = T[q][tape.get(h, 0)]
        if act is None or act == HALT:
            return {'halted': n, 'beeps': beeps, 'boops': boops, 'steps': n, 'how': act}
        w, mv, nxt = act
        tape[h] = w
        h += 1 if mv == 'R' else -1
        q = nxt
    return {'halted': None, 'beeps': beeps, 'boops': boops, 'steps': steps, 'how': None}


# --- export -----------------------------------------------------------------

def _order(T, start):
    order = [start] + [q for q in T if q != start]
    assert order[0] == start and set(order) == set(T), 'start missing or duplicate states'
    return order


def tables(T, start, beep=None, boop=None):
    """Return (order, idx, txt, tbl_lines, std) in the repo's machine formats."""
    order = _order(T, start)
    idx = {s: i for i, s in enumerate(order)}

    def nxt_i(a):
        return idx[a[2]] if a[2] != HALT else -1

    def txt_act(a):
        return '---' if (a is None or a == HALT) else f'{a[0]}{a[1]}{nxt_i(a)}'

    txt = '_'.join(','.join(txt_act(a) for a in T[s]) for s in order)
    tbl = [f'{len(order)} {idx[beep] if beep else -1}']
    for s in order:
        row = []
        for a in T[s]:
            row += ['0', '0', '-1'] if (a is None or a == HALT) else \
                   [str(a[0]), '1' if a[1] == 'R' else '0', str(nxt_i(a))]
        tbl.append(' '.join(row))
    L = lambda i: chr(ord('A') + i)
    std = '_'.join(''.join('---' if (a is None or a == HALT) else f'{a[0]}{a[1]}{L(nxt_i(a))}'
                           for a in T[s]) for s in order)
    return order, idx, txt, tbl, std


def export(T, start, name, out, beep=None, boop=None, property='', reference='', design=''):
    order, idx, txt, tbl, std = tables(T, start, beep, boop)
    meta = {'name': name, 'states': len(order), 'start': 0,
            'beep': idx[beep] if beep else -1, 'boop': idx[boop] if boop else -1,
            'sha256': hashlib.sha256(txt.encode()).hexdigest(),
            'reference': reference, 'design': design,
            'format': "states '_'-separated; state = 'w0M0n0,w1M1n1'; '---' halt/undefined; start = 0",
            'state_names': order, 'standard_text': std if len(order) <= 26 else '',
            'property': property}
    meta = {k: v for k, v in meta.items() if v != '' and not (k in ('beep', 'boop') and v == -1)}
    os.makedirs(out, exist_ok=True)
    open(f'{out}/{name}.txt', 'w').write(txt + '\n')
    open(f'{out}/{name}.tbl', 'w').write('\n'.join(tbl) + '\n')
    open(f'{out}/{name}.json', 'w').write(json.dumps(meta, indent=1) + '\n')
    return meta


# --- golf: feed native/exact.py, preserving specified halts --------------------

def to_exact(T, start, beep=None):
    """Build (t, protected) for native.exact.minimize.

    States are 0..n-1 in export order; a specified HALT becomes a pointer to an extra protected
    sink state (index n) that is incompatible with every real state, so two states merge only if
    they halt on exactly the same inputs.  Don't-cares stay None.  ``protected`` lists states the
    minimiser must never merge (the beep state and the halt sink).
    """
    order = _order(T, start)
    idx = {s: i for i, s in enumerate(order)}
    n = len(order)
    sink = n
    t = []
    for s in order:
        row = []
        for a in T[s]:
            if a is None:
                row.append(None)                       # genuine don't-care
            elif a == HALT:
                row.append((0, 0, sink))               # specified halt -> protected sink
            else:
                row.append((a[0], 1 if a[1] == 'R' else 0, idx[a[2]]))
        t.append(row)
    t.append([(0, 0, sink), (0, 0, sink)])             # the sink: self-loop, never merged
    protected = [sink] + ([idx[beep]] if beep else [])
    return t, protected, order, sink


def reduce(T, start, beep=None):
    """Exact-equivalence pre-pass (Moore partition refinement): merge states whose rows are
    identical up to the classes of their successors, treating a don't-care, a HALT and the beep
    state as distinct atoms.  Always sound (it merges only truly equivalent states), fast, and it
    shrinks compiled machines a lot before the SAT golf."""
    order = _order(T, start)
    cls = {s: (0 if s != beep else 1) for s in order}
    while True:
        sig = {}
        new = {}
        for s in order:
            key = (cls[s],) + tuple(a if a is None or a == HALT else (a[0], a[1], cls[a[2]])
                                    for a in T[s])
            new[s] = sig.setdefault(key, len(sig))
        if len(sig) == len(set(cls.values())):
            break
        cls = new
    rep = {}
    for s in order:
        rep.setdefault(cls[s], s)
    T2 = {rep[cls[s]]: tuple(a if a is None or a == HALT else (a[0], a[1], rep[cls[a[2]]])
                             for a in T[s]) for s in order if rep[cls[s]] == s}
    return T2, rep[cls[start]], (rep[cls[beep]] if beep else None)


def golf(T, start, beep=None, verbose=False, **kw):
    """Exact-minimise with native/exact.py, preserving specified halts and the beep state.

    Returns a new machine dict ``T2`` (states renamed q0, q1, ...), its start name and beep name.
    """
    import sys
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'native'))
    import exact
    T, start, beep = reduce(T, start, beep)
    has_halt = any(a == HALT for s in T for a in T[s])
    t, _, order, sink = to_exact(T, start, beep)
    bidx = order.index(beep) if beep else None
    if has_halt:
        out, _, cls = exact.minimize(t, beep=sink, protect=([bidx] if beep else []),
                                     start=0, verbose=verbose, ret_map=True, **kw)
        sc = cls[sink]
    else:                                              # no specified halt: drop the sink row
        out, _, cls = exact.minimize(t[:-1], beep=(bidx if beep else 0), start=0,
                                     verbose=verbose, ret_map=True, **kw)
        sc = None
    reps = [c for c in range(len(out)) if c != sc]
    ren = {c: i for i, c in enumerate(reps)}
    name = {c: f'q{i}' for c, i in ren.items()}
    T2 = {}
    for c in reps:
        row = []
        for a in out[c]:
            if a is None:
                row.append(None)
            elif a[2] == sc:
                row.append(HALT)
            else:
                row.append((a[0], 'R' if a[1] else 'L', name[a[2]]))
        T2[name[c]] = tuple(row)
    return T2, name[cls[0]], (name[cls[bidx]] if beep else None)
