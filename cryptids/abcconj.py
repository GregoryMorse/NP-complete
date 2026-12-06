"""abc conjecture (BBBB, the flagship): a beep/boop machine that pseudoquasihalts iff abc fails.

The form used (the user's):  for every n >= 1 there is K >= 1 such that every coprime a + b = c
satisfies  c^n <= K * rad(abc)^(n+1).   Fixing n gives a different (weaker) statement; abc is
the conjunction over all n, a Pi_3 sentence, so its negation is Sigma_3 - exactly the shape of
pseudoquasihalting ("some output value recurs infinitely often").

The machine keeps one counter K_n per active n (a FIFO queue on the tape, rotated once per
triple) and walks every composition a + b = c (c = 2, 3, ...), skipping pairs that share a prime (found
while computing rad).  For each triple, with r = rad(a b c), and each active n it tests
    floor(c^n / r^(n+1)) >= K_n        (equivalently c^n >= K_n r^(n+1); equality is impossible)
and on success sets K_n += 1 and outputs n: n beeps, then a boop.  After each triple one more n
becomes active (K = 1).

  * abc false: some n has c^n / r^(n+1) unbounded, so every K_n is exceeded by infinitely many
    triples; K_n grows forever and the value n is output infinitely often -> pseudoquasihalts.
  * abc true: every K_n stops growing (it never passes the bound for n), so every value is output
    finitely often -> no value recurs forever -> does not pseudoquasihalt.

rad is computed by trial division with each factor divided out of x = abc (so every divisor that
divides the remaining x is a prime); a prime dividing both a and b rejects the pair.
"""
import math

import ustack

E = 0          # the round marker in the queue: an empty block (every K is >= 1)


def program(grow=True, rpow=2):
    P = [('push', 1, 'a'), ('push', 1, 'b'),
         ('label', 'TRIPLE'),                               # [a b]
         ('addnew', 'a', 'b', 'c'), ('push', 2, 'd'), ('push', 1, 'r'),
         ('mulnew', 'a', 'b', 't'), ('mulnew', 't', 'c', 'x'), ('remove', 't'),
         # rad(abc) by trial division, dividing each prime out of x; a prime dividing both a
         # and b means (a, b) is not coprime: skip the pair
         ('label', 'FAC'),                                  # [a b c d r x]
         ('jeq1', 'x', 'FDONE'),
         ('modnew', 'x', 'd', 't'), ('jzp', 'DIVS'),
         ('label', 'NXT'), ('inc', 'd'), ('goto', 'FAC'),
         ('label', 'DIVS'),
         ('modnew', 'a', 'd', 't'), ('jzp', 'DA'),
         ('label', 'PRIME'),
         ('mulnew', 'r', 'd', 't'), ('remove', 'r'), ('_rename', 'r'),     # [a b c d x r]
         ('divnew', 'x', 'd', 't'), ('remove', 'x'), ('_rename', 'x'),     # [a b c d r x]
         ('label', 'DL'),
         ('modnew', 'x', 'd', 't'), ('jzp', 'DIVX'), ('goto', 'NXT'),
         ('label', 'DIVX'),
         ('divnew', 'x', 'd', 't'), ('remove', 'x'), ('_rename', 'x'), ('goto', 'DL'),
         ('label', 'DA'),
         ('modnew', 'b', 'd', 't'), ('jzp', 'NOTCOP'), ('goto', 'PRIME'),
         ('label', 'NOTCOP'), ('dropn', 4), ('goto', 'NEXT'),
         ('label', 'FDONE'),
         ('dropn', 1), ('remove', 'd'),                     # [a b c r]
         ('push', 1, 'n'), ('dup', 'c', 'L')]
    if rpow == 1:
        P += [('dup', 'r', 'R')]
    else:
        P += [('dup', 'r', 't'), ('mulnew', 't', 'r', 'R'), ('remove', 't')]
    P += [('label', 'NLOOP'),                               # [a b c r n L R]
          ('popq', 'K'), ('jz', 'K', 'ROUND'),
          ('divnew', 'L', 'R', 'X'),                        # floor(c^n / r^(n+1))
          ('jltp', 'K', 'KEEP'),
          ('inc', 'K'), ('beepn', 'n'), ('boop',),
          ('label', 'KEEP'),
          ('pushq',), ('inc', 'n'),
          ('mulnew', 'L', 'c', 't'), ('remove', 'L'), ('_rename', 'L'),
          ('mulnew', 'R', 'r', 't'), ('remove', 'R'), ('_rename', 'R'),
          ('goto', 'NLOOP'),
          ('label', 'ROUND'),                               # popped the marker
          ('dropn', 6)]                                     # [a b]
    if grow:
        P += [('push', 1, 'K'), ('pushq',)]
    P += [('push', E, 'K'), ('pushq',),
          # next composition of c = a + b, then of c + 1
          ('label', 'NEXT'),
          ('jeq1', 'b', 'NEWC'), ('inc', 'a'), ('dec', 'b'), ('goto', 'TRIPLE'),
          ('label', 'NEWC'),                                # [a 1] -> [1 a] -> [1 a+1]
          ('jeq1', 'a', 'NC2'), ('dec', 'a'), ('inc', 'b'), ('goto', 'NEWC'),
          ('label', 'NC2'), ('inc', 'b'), ('goto', 'TRIPLE')]
    return P


def build(grow=True, nk=1, rpow=2):
    """grow=False keeps the active n fixed; nk: active n at the start (1 for the real machine);
    rpow: R starts at r^rpow (2 for abc; 1 is a test oracle whose condition c^n >= K r^n fires
    on small triples)."""
    return ustack.build(program(grow, rpow), queue=[E] + [1] * nk)


def pairs():
    """The machine's order: compositions a + b = c of c = 2, 3, ..., coprime ones only."""
    c = 2
    while True:
        for a in range(1, c):
            b = c - a
            if math.gcd(a, b) == 1:
                yield a, b
        c += 1


def rad(x):
    r, d = 1, 2
    while x > 1:
        if x % d == 0:
            r *= d
            while x % d == 0:
                x //= d
        d += 1
    return r


def reference(ntriples, grow=True, nk=1, rpow=2):
    """The machine's output values (one per boop) and the X computed at every test."""
    Ks = [1] * nk
    out, xs = [], []
    it = pairs()
    for _ in range(ntriples):
        a, b = next(it)
        c = a + b
        r = rad(a * b * c)
        L, R = c, r ** rpow
        for i in range(len(Ks)):
            X = L // R
            xs.append(X)
            if X >= Ks[i]:
                Ks[i] += 1
                out.append(i + 1)
            L *= c
            R *= r
        if grow:
            Ks.append(1)
    return out, xs
