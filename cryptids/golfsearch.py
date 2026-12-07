"""Tighten a cryptid's 2-symbol table: entry-side local search + exact merge (as for Z_P).

    python3 cryptids/golfsearch.py NAME search [passes] [seeds]   local search over entry sides
    python3 cryptids/golfsearch.py NAME build [budget]            compile with the saved sides,
                                                                   golf (greedy + exact SAT) and
                                                                   re-export if it is smaller

The compiler (native/compile2 via compile42.compile_sides) enters every logical state on one of
the two cells of the symbol pair it reads; `sides/NAME.json` stores the choice.  The search
flips one state's side at a time and keeps the flip when the best greedy merge over a few seeds
does not grow (the objective of native/sides2.py).  `build` then runs tm.golf with a larger
exact-SAT budget.  Halts, beep and boop are preserved exactly as in tm.golf.
"""
import importlib
import json
import os
import random
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE, os.path.join(HERE, '..', 'native')]
import compile42  # noqa: E402
import tm  # noqa: E402

MACH = os.path.join(HERE, '..', 'machines')
SIDES = os.path.join(HERE, 'sides')

# name: (module, builder, export name, property)
SPECS = {
    'cuboid': ('cuboid', 'cuboid', 'perfectcuboid_native', None),
    'gilbreath': ('gilbreath', 'gilbreath', 'gilbreath_native', None),
    'abc': ('abcrad', 'machine', 'abc_native', None),
    'singmaster': ('singmaster', 'singmaster', 'singmaster_native', None),
    'erdosmoser': ('erdosmoser', 'erdosmoser', 'erdosmoser_native', None),
    'lychrel': ('lychrel', 'lychrel', 'lychrel196_native', None),
    'erdosstraus': ('erdosstraus', 'erdosstraus', 'erdosstraus_native', None),
    'beal': ('beal', 'beal', 'beal_native', None),
    'hadamard': ('hadamard', 'hadamard', 'hadamard_native', None),
    'graceful': ('graceful', 'graceful', 'graceful_native', None),
}


def load(name):
    mod, fn, out, _ = SPECS[name]
    m = importlib.import_module(mod)
    r = getattr(m, fn)()
    if isinstance(r, tuple):
        g, halts = r
    else:
        g, halts = r, set()          # beep machines: no specified halts
    beep = getattr(g, 'beep', None) or getattr(m, 'BEEP', None)
    boop = getattr(g, 'boop', None) or getattr(m, 'BOOP', None)
    if name in ('abc',):
        beep, boop = m.BEEP, m.BOOP
    return g, halts, beep, boop


def compiled(g, halts, beep, boop, side):
    return compile42.compile_sides(g, halts=halts, beep=beep, boop=boop, side=side)


def greedy(T, s, b, bo, seeds):
    """Best greedy merge size over `seeds` merge orders (tm.golf's first stage)."""
    import dcmin
    T, s, b, bo = tm.reduce4(T, s, b, bo)
    t, _, order, sink = tm.to_exact(T, s, b)
    prot = [sink] + [order.index(x) for x in (b, bo) if x]
    t3 = [list(r) + [(0, 0, 0)] for r in t]
    for k, p in enumerate(prot):
        t3[p][2] = (k + 1, 0, 0)
    best = None
    for sd in range(seeds):
        r = random.Random(sd)
        out = dcmin.merge_all(t3, sink, order=None if sd == 0 else
                              (lambda xs: r.sample(xs, len(xs))))[0]
        best = len(out) if best is None else min(best, len(out))
    return best


def saved_sides(name):
    p = os.path.join(SIDES, f'{name}.json')
    return json.load(open(p)) if os.path.exists(p) else {}


def search(name, passes=2, seeds=3):
    g, halts, beep, boop = load(name)
    side = saved_sides(name)
    def obj(sd):
        try:
            return greedy(*compiled(g, halts, beep, boop, sd), seeds)
        except AssertionError:       # this side choice is not compilable
            return 10 ** 9
    best = obj(side)
    print(name, 'start', best, flush=True)
    qs = sorted({q for q, _ in g.d} - {g.start})
    rnd = random.Random(0)
    os.makedirs(SIDES, exist_ok=True)
    for p in range(passes):
        rnd.shuffle(qs)
        for q in qs:
            cur = side.get(q)
            trial = dict(side)
            trial[q] = 1 - (cur if cur is not None else default_side(g, q))
            c = obj(trial)
            if c <= best:
                if c < best:
                    print(name, 'pass', p, q, best, '->', c, flush=True)
                best, side = c, trial
                json.dump(side, open(os.path.join(SIDES, f'{name}.json'), 'w'), indent=0,
                          sort_keys=True)
    print(name, 'searched', best, flush=True)
    return best


def default_side(g, q):
    import copy
    import compile2
    mm = copy.deepcopy(g)
    for n in {n for (_, _, n) in mm.d.values()} - {p for p, _ in mm.d}:
        mm.d[(n, 'B')] = ('B', 'R', n)      # a halt-only target (as compile_sides does)
    return compile2.default_sides(mm).get(q, 0)


def build(name, budget=20_000_000):
    g, halts, beep, boop = load(name)
    T, s, b, bo = compiled(g, halts, beep, boop, saved_sides(name))
    t0 = time.time()
    r = tm.golf(T, s, beep=b, boop=bo, verbose=False, budget=budget, seeds=12)
    T2, s2, b2 = r[:3]
    bo2 = r[3] if bo else None
    mod, _, out, _ = SPECS[name]
    old = json.load(open(os.path.join(MACH, f'{out}.json')))
    print(name, 'golfed', len(T2), 'was', old['states'], round(time.time() - t0), 's', flush=True)
    if len(T2) < old['states']:
        tm.export(T2, s2, out, MACH, beep=b2, boop=bo2, property=old.get('property', ''),
                  reference=old.get('reference', ''), design=old.get('design', ''))
        p = os.path.join(MACH, f'{out}.json')
        meta = json.load(open(p))
        meta['sides'] = saved_sides(name)       # formal/gen_cryptid.py recompiles with these
        json.dump(meta, open(p, 'w'), indent=1)
        print(name, 'exported', len(T2), flush=True)
    return len(T2)


if __name__ == '__main__':
    name, what = sys.argv[1], sys.argv[2]
    if what == 'search':
        search(name, *map(int, sys.argv[3:5]))
    else:
        build(name, *map(int, sys.argv[3:4]))
