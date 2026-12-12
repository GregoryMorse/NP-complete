"""A prime generator as a 4-symbol logical machine: it enters state `PR` exactly once for each
prime m = 2, 3, 5, 7, 11, ... in order, and runs forever.  A reusable building block (primes feed
the Gilbreath, Mersenne and Singmaster cryptids), not itself a cryptid.

Persistent layout, growing rightward from a left wall `M`:

    [wall] M 1^m M 1^d M                 (m the candidate, d the current trial divisor)

Per candidate: if m == d the candidate is prime (no divisor in 2..m-1); else test d | m, advancing d
on failure and moving to the next candidate on success.  The left wall is recognised by a blank or a
`0` (home marker) immediately to its left, so the same machine works standalone or spliced to the
right of a `0` home cell.
"""
import logic
import gadgets

PRIME = 'PR'


def prime_generator():
    g = logic.LTM('n0')
    # INIT: build  M 11 M 11 M  (m=2, d=2), return to the left wall, enter the compare
    for a, b, nx in [('n0', 'M', 'n1'), ('n1', '1', 'n2'), ('n2', '1', 'n3'),
                     ('n3', 'M', 'n4'), ('n4', '1', 'n5'), ('n5', '1', 'n6')]:
        g.t(a, 'B', b, 'R', nx)
    g.t('n6', 'B', 'M', 'L', 'nret')
    g.t('nret', '1', '.', 'L', 'nret')
    g.t('nret', 'M', '.', 'L', 'nret')
    g.t('nret', 'B', '.', 'R', 'cm0')
    # compare m,d : eq -> prime, neq -> run mod
    g.d.update(gadgets.cmp_block('cm', eq='gEQ', neq='gMOD').d)
    # mod m,d : div -> next candidate, ndiv -> d++
    g.d.update(gadgets.mod_block('md', div='gCOMP', ndiv='gINCD').d)
    g.t('gMOD', '1', '.', 'L', 'mdinit')
    g.t('gEQ', '1', '.', 'L', 'PR')
    g.t('gCOMP', '1', '.', 'L', 'NC')
    g.t('gINCD', '1', '.', 'L', 'INCD0')
    # prime: emit (PR entered once per prime), then advance to the next candidate
    g.t('PR', 'M', '.', 'R', 'NC1')
    # next candidate: m++ (middle M becomes a 1), rewrite d = 2, erase the old d tail
    g.t('NC', 'M', '.', 'R', 'NC1')
    g.t('NC1', '1', '.', 'R', 'NC1')
    g.t('NC1', 'M', '1', 'R', 'NCw0')
    for st, nxt in [('NCw0', 'NCw1'), ('NCw1', 'NCw2'), ('NCw2', 'NCw3'), ('NCw3', 'NCe')]:
        w = 'M' if st in ('NCw0', 'NCw3') else '1'
        for sym in 'B01M':
            g.t(st, sym, w, 'R', nxt)
    g.t('NCe', '1', 'B', 'R', 'NCe')
    g.t('NCe', 'M', 'B', 'R', 'NCe')
    g.t('NCe', 'B', '.', 'L', 'WL')
    # d++ : append a 1 at the right wall
    g.t('INCD0', 'M', '.', 'R', 'INCDm')
    g.t('INCDm', '1', '.', 'R', 'INCDm')
    g.t('INCDm', 'M', '.', 'R', 'INCDd')
    g.t('INCDd', '1', '.', 'R', 'INCDd')
    g.t('INCDd', 'M', '1', 'R', 'INCDw')
    g.t('INCDw', 'B', 'M', 'L', 'WL')
    # walk left to the left wall (an M with blank or a 0 home cell to its left), then compare
    g.t('WL', '1', '.', 'L', 'WL')
    g.t('WL', 'B', '.', 'L', 'WL')
    g.t('WL', 'M', '.', 'L', 'WLm')
    g.t('WLm', 'B', '.', 'R', 'cm0')
    g.t('WLm', '0', '.', 'R', 'cm0')
    g.t('WLm', '1', '.', 'L', 'WL')
    g.t('WLm', 'M', '.', 'L', 'WL')
    g.beep = PRIME
    return g


def emitted(g, k, maxsteps=5_000_000):
    """Run g from the blank tape; return the first k values m seen at state PR."""
    tape, h, q = {}, 0, g.start
    out = []
    for _ in range(maxsteps):
        if q == PRIME:
            i, c = 1, 0
            while tape.get(i, 'B') in ('0', '1'):
                c += tape.get(i) == '1'
                i += 1
            out.append(c)
            if len(out) >= k:
                return out
        tr = g.d.get((q, tape.get(h, 'B')))
        if tr is None:
            return out + [('HALT', q)]
        tape[h], mv, q = tr
        h += 1 if mv == 'R' else -1
    return out + [('TIMEOUT',)]
