"""Compile a 4-symbol logical machine (native/logic.py LTM, symbols B M 0 1) to a 2-symbol
Turing machine in the cryptids/tm.py dict form, preserving specified halts and beep/boop states.

Each logical cell is two physical cells, encoded (first cell = p0, second = p1):
    B=(0,0)  M=(0,1)  0=(1,0)  1=(1,1)                  (native/final.ENC)
The head sits on the first (even) physical cell at the start of every logical step. A logical
transition (read S, write W, move, next) becomes:
    R0@q   read p0, move R                       -> R1@q@<p0>
    R1@q@b read p1; now S is known               -> WB@q@S   (or HALT if (q,S) undefined)
    WB@q@S write p1=w1 was already... (see below)
We write the second cell first (we are on it), step back, write the first cell, then step over
the logical cell in the move direction.  A missing logical transition compiles to a specified
HALT.  The logical start/beep/boop states map to their R0@ states (entered once per visit).
"""
from tm import HALT

ENC = {'B': (0, 0), 'M': (0, 1), '0': (1, 0), '1': (1, 1)}
DEC = {v: k for k, v in ENC.items()}


def compile(m, beep=None, boop=None, halts=None):
    """m: a native.logic.LTM.  Returns (T, start, beep2, boop2) for tm.py.

    halts: if given, the set of logical (state, symbol) pairs that are *specified* halts; every
    other undefined logical transition becomes a don't-care (None) that golfing may fill.  If
    omitted, every undefined logical transition is a specified halt."""
    T = {}

    def R0(q):
        return f'R0@{q}'

    def R1(q, b0):
        return f'R1@{q}@{b0}'

    def WB(q, s):
        return f'WB@{q}@{s}'

    def SK(n, mv):
        return f'SK@{n}@{mv}'

    # read phase: R0 reads p0 (identity write, move R); R1 reads p1 and dispatches on S
    states = {q for q, _ in m.d} | {n for (_, _, n) in m.d.values()} | set(q for q, _ in halts or ())
    for q in sorted(states):
        T[R0(q)] = ((0, 'R', R1(q, 0)), (1, 'R', R1(q, 1)))
        for b0 in (0, 1):
            branch = []
            for b1 in (0, 1):
                s = DEC[(b0, b1)]
                tr = m.d.get((q, s))
                if tr is not None:
                    branch.append(WB(q, s))
                elif halts is None or (q, s) in halts:
                    branch.append(HALT)
                else:
                    branch.append(None)
            T[R1(q, b0)] = (_entry(branch[0], m, q, DEC[(b0, 0)]),
                            _entry(branch[1], m, q, DEC[(b0, 1)]))
    # write phase: WB writes w0 on the 1st cell (w1 was written by R1), steps into move dir
    for (q, s), (w, mv, n) in m.d.items():
        w0, _ = ENC[w if w != '.' else s]
        T[WB(q, s)] = _wb(w0, mv, n)
    # skip states: after writing w0 on the 1st cell, cross the logical cell to the next even cell
    seen = set()
    for (q, s), (w, mv, n) in m.d.items():
        key = (n, mv)
        if key in seen:
            continue
        seen.add(key)
        if mv == 'R':                 # at 1st cell; R to 2nd, R to next even
            T[SK(n, mv)] = ((0, 'R', R0(n)), (1, 'R', R0(n)))
        else:                         # at 1st cell; L to prev 2nd, L to prev even
            T[SK(n, mv)] = ((0, 'L', R0(n)), (1, 'L', R0(n)))
    start = R0(m.start)
    return T, start, (R0(beep) if beep else None), (R0(boop) if boop else None)


def _entry(target, m, q, s):
    """R1's branch cell: if it is a WB (defined transition) we move L onto the 1st cell here,
    writing p1 first; if HALT, halt in place."""
    if target == HALT or target is None:
        return target
    w = m.d[(q, s)][0]
    _, w1 = ENC[w if w != '.' else s]
    return (w1, 'L', target)          # write 2nd cell, step L onto 1st cell


def _wb(w0, mv, n):
    # on the 1st cell: write w0, then move toward the next logical cell via a skip state
    return ((w0, mv, f'SK@{n}@{mv}'), (w0, mv, f'SK@{n}@{mv}'))


HSINK = '__HALT__'


def compile_sides(m, halts=None, beep=None, boop=None, side=None):
    """The repo's side-aware 4->2 compiler (native/compile2.compile_sides: each logical state
    is entered on the pair cell it reads first, skipped reads and writes are folded away) wrapped
    for tm.py: specified halts survive as HALT, every other undefined transition is a don't-care,
    and beep/boop map to the states entered once per logical visit.

    Returns (T, start, beep2, boop2)."""
    import copy
    import os
    import sys
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'native'))
    import compile2
    mm = copy.deepcopy(m)
    halts = set(halts) if halts is not None else {
        (q, s) for q in {q for q, _ in m.d} for s in 'BM01' if (q, s) not in m.d}
    for (q, s) in halts:
        mm.d[(q, s)] = (s, 'R', HSINK)
    mm.d[(HSINK, 'B')] = ('B', 'R', HSINK)       # placeholder row so the sink is a state
    mm.beep = beep if beep is not None else m.start
    sd = compile2.default_sides(mm)
    if side:
        sd.update(side)
    sd[mm.start] = 0
    sd[HSINK] = 0
    table, _, names = compile2.compile_sides(mm, ENC, sd)
    key = {v: k for k, v in names.items()}
    dead = {i for i, k in key.items() if HSINK in k}
    name = {i: '/'.join(map(str, key[i])) for i in range(len(table))}
    T = {}
    for i, row in enumerate(table):
        if i in dead:
            continue
        T[name[i]] = tuple(None if a is None else (HALT if a[2] in dead else (a[0], a[1], name[a[2]]))
                           for a in row)
    pn = lambda q: name[names[('P', q)]] if q is not None else None
    return T, pn(m.start), pn(beep), pn(boop)
