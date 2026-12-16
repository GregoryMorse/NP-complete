"""Deterministic controls for the encoding and proof experiments in Atlas 0.2."""
from itertools import product
from random import Random

from np.circuits import CircuitCNF
from np.model import CNF
from np.testing.solver_cases import disguise


def union(*blocks):
    rows = []
    offset = 0
    for p in blocks:
        rows.extend(tuple(l+offset if l > 0 else l-offset for l in c) for c in p.clauses)
        offset += p.nvars
    return CNF(offset, tuple(rows))


def xor_rows(support, bit):
    return [tuple(-i if b else i for i, b in zip(support, bits))
            for bits in product((0, 1), repeat=len(support)) if sum(bits) % 2 != bit]


def cubic(n, seed, *, odd=True):
    """Cycle plus a random perfect matching. Parallel edges are legal."""
    if n < 4 or n % 2:
        raise ValueError("need even n >= 4")
    rng = Random(seed)
    perm = rng.sample(range(n), n)
    chord = [0]*n
    for i, v in enumerate(perm):
        chord[v] = n+1+i//2
    rhs = [rng.randrange(2) for _ in range(n-1)]
    rhs.append((sum(rhs) + int(odd)) % 2)
    rows = [c for i in range(n)
            for c in xor_rows((i+1, 1+(i+1)%n, chord[i]), rhs[i])]
    return disguise(CNF(n+n//2, tuple(rows)), seed+1)


def _totalizer(p, signals, limit):
    def tree(xs):
        if len(xs) == 1:
            return xs
        n = len(xs)//2
        a, b = tree(xs[:n]), tree(xs[n:])
        out = [p.fresh() for _ in range(min(limit+1, len(xs)))]
        for t, y in enumerate(out, 1):
            for i in range(max(0, t-len(b)), min(t, len(a))+1):
                clause = [y]
                if i:
                    clause.append(-a[i-1])
                if t-i:
                    clause.append(-b[t-i-1])
                p.clause(clause)
        return out
    p.clause((-tree(signals)[limit],))


def _sequential(p, signals, limit):
    previous = []
    for i, x in enumerate(signals):
        if len(previous) == limit:
            p.clause((-x, -previous[-1]))
        if i+1 == len(signals):
            break
        nxt = [p.fresh() for _ in range(min(limit, i+1))]
        p.clause((-x, nxt[0]))
        for j, prior in enumerate(previous):
            p.clause((-prior, nxt[j]))
            if j+1 < limit:
                p.clause((-x, -prior, nxt[j+1]))
        previous = nxt


def unary_case(width, errors, seed, counter, *, unused=0):
    """Planted noisy parity using one-direction unary threshold implications."""
    if not 1 <= errors < 2*width or not 1 <= width-unused:
        raise ValueError("invalid error or dimension bound")
    p = CircuitCNF(width, constant=False)
    rng = Random(seed)
    word = rng.getrandbits(width)
    flips = set(rng.sample(range(2*width), errors))
    signals = []
    for i in range(2*width):
        mask = rng.randrange(1, 1 << (width-unused))
        coords = [j+1 for j in range(width) if mask >> j & 1]
        rng.shuffle(coords)
        signal = coords.pop()
        for v in coords:
            signal = p.xor_gate(signal, v)
        label = ((word & mask).bit_count() & 1) ^ (i in flips)
        signals.append(-signal if label else signal)
    {"totalizer": _totalizer, "sinz": _sequential}[counter](p, signals, errors)
    return disguise(p.finish(), seed+101)
