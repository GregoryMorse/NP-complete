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
    return reduce4(T, start, beep)[:3]


def reduce4(T, start, beep=None, boop=None):
    """Exact-equivalence pre-pass (Moore partition refinement): merge states whose rows are
    identical up to the classes of their successors, treating a don't-care, a HALT and the beep
    state as distinct atoms.  Always sound (it merges only truly equivalent states), fast, and it
    shrinks compiled machines a lot before the SAT golf."""
    order = _order(T, start)
    cls = {s: (2 if s == boop else 1 if s == beep else 0) for s in order}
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
    return (T2, rep[cls[start]], (rep[cls[beep]] if beep else None),
            (rep[cls[boop]] if boop else None))


def golf(T, start, beep=None, boop=None, verbose=False, budget=2_000_000, seeds=8):
    """Minimise state count, preserving specified halts and the beep/boop states.

    Moore reduction, then the best of a few randomised greedy merges (native/dcmin.py), then an
    exact SAT search (native/exact.py) seeded with the greedy merge and bounded below it, under a
    conflict budget; if the budget runs out the best merge found so far is kept.  Protected states
    (halt sink, beep, boop) get a private write value in an extra pseudo-symbol column, so no
    merge - greedy or exact - can touch them.  Returns (T2, start_name, beep_name, boop_name) if
    boop is given, else (T2, start_name, beep_name).
    """
    import random
    import sys
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'native'))
    import exact
    import dcmin
    T, start, beep, boop = reduce4(T, start, beep, boop)
    t, _, order, sink = to_exact(T, start, beep)
    prot = [sink] + [order.index(x) for x in (beep, boop) if x]
    t3 = [list(r) + [(0, 0, 0)] for r in t]
    for k, p in enumerate(prot):
        t3[p][2] = (k + 1, 0, 0)
    best = None
    for sd in range(seeds):
        r = random.Random(sd)
        g, _, mp = dcmin.merge_all(t3, sink, order=None if sd == 0 else
                                   (lambda xs: r.sample(xs, len(xs))), ret_map=True)
        if best is None or len(g) < len(best[0]):
            best = (g, mp)
    if verbose:
        print('reduced', len(t3), 'greedy', len(best[0]), flush=True)
    out, cls = best
    try:
        o2, _, c2 = exact.minimize(t3, sink, start=0, bound=len(out) - 1, budget=budget,
                                   hint=cls, verbose=verbose, ret_map=True)
        if len(o2) < len(out):
            out, cls = o2, c2
    except Exception as e:                     # pragma: no cover - keep the greedy merge
        if verbose:
            print('exact failed', e)
    sc = cls[sink]
    reps = [c for c in range(len(out)) if c != sc]
    name = {c: f'q{i}' for i, c in enumerate(reps)}
    T2 = {}
    for c in reps:
        T2[name[c]] = tuple(None if a is None else (HALT if a[2] == sc else
                            (a[0], 'R' if a[1] in (1, 'R') else 'L', name[a[2]])) for a in out[c][:2])
    res = (T2, name[cls[0]], name[cls[order.index(beep)]] if beep else None)
    return res + ((name[cls[order.index(boop)]],) if boop else ())
