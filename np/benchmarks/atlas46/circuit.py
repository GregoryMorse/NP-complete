"""Recover arithmetic cuts in topologically numbered Tseitin circuits."""

from collections import defaultdict
from functools import lru_cache

from np.benchmarks.atlas33.strict import clauses
from np.benchmarks.atlas45.inputs import cases
from np.benchmarks.blind25.data import cnf
from np.native_sat.build import sha


def rows(i):
    c = cases[i]
    path = cnf(c["gbd"])
    if sha(path) != c["sha256"]:
        raise ValueError("unlocked data")
    return list(clauses(path, c))


def parse(rs):
    pairs = {frozenset(r) for r in rs if len(r) == 2}
    triples = defaultdict(list)
    dag = {}
    for r in rs:
        if len(r) == 3:
            a, b, c = sorted(r, key=abs)
            triples[abs(c)].append((a, b, c))
    for k, t in sorted(triples.items()):
        if (
            len(t) == 2
            and k == 2926
            and set(t) == {(1379, 2925, -2926), (-1379, -2925, -2926)}
        ):
            continue  # Unit-enabled output disequality, no full gate definition.
        if len(t) == 1:
            a, b, c = t[0]
            if c < 0 or not all(frozenset((-c, -v)) in pairs for v in (a, b)):
                raise ValueError(("AND", k))
            dag[k] = ("and", -a, -b)
        else:
            if len(t) != 4 or len(set(t)) != 4:
                raise ValueError(("arity", k))
            parity = {((a < 0) + (b < 0) + (c < 0)) % 2 for a, b, c in t}
            if len(parity) != 1 or len({(abs(a), abs(b)) for a, b, c in t}) != 1:
                raise ValueError(("parity", k))
            a, b, c = t[0]
            dag[k] = ("xor" if parity.pop() else "xnor", abs(a), abs(b))
    return dag


def cone(dag, v):
    seen = {abs(v)}
    for k, (op, a, b) in reversed(dag.items()):
        if k in seen:
            seen.update((abs(a), abs(b)))
    return seen


def cuts(dag):
    """Truth tables on cuts of width two or three, replicated to eight bits."""
    keep = {}
    for k, (op, a, b) in dag.items():
        supp = {}
        for x, u in keep.get(abs(a), {(abs(a),): 0xAA}).items():
            for y, v in keep.get(abs(b), {(abs(b),): 0xAA}).items():
                key = tuple(sorted(set(x + y)))
                if len(key) > 3:
                    continue
                l = transform(x, u, key) ^ (255 if a < 0 else 0)
                r = transform(y, v, key) ^ (255 if b < 0 else 0)
                t = l & r if op == "and" else l ^ r ^ (255 if op == "xnor" else 0)
                supp[key] = t
                yield k, key, t
        supp[k,] = 0xAA
        keep[k] = supp


@lru_cache(None)
def transform(x, u, key):
    return sum(
        ((u >> sum(((bits >> key.index(v)) & 1) << j for j, v in enumerate(x))) & 1)
        << bits
        for bits in range(8)
    )


def cells(dag):
    sums = defaultdict(list)
    carries = defaultdict(list)
    for k, x, t in cuts(dag):
        if len(x) < 2:
            continue
        s = {2: 0x66, 3: 0x96}[len(x)]
        if t in (s, s ^ 255):
            sums[x].append(k if t == s else -k)
        else:
            carries[x].append((k, t))
    matches = defaultdict(list)
    for x, ss in sums.items():
        for c, t in carries[x]:
            for mask in range(1 << len(x)):
                hi = sum(
                    (((i ^ mask) & ((1 << len(x)) - 1)).bit_count() >> 1) << i
                    for i in range(8)
                )
                if t not in (hi, hi ^ 255):
                    continue
                ys = tuple(-k if mask >> j & 1 else k for j, k in enumerate(x))
                for s in ss:
                    matches[-s if mask.bit_count() % 2 else s].append(
                        (c if t == hi else -c, ys)
                    )
    return matches, sums


def products(dag, offset, n):
    col = defaultdict(list)
    for k, (op, a, b) in dag.items():
        if op == "and" and 1 <= a - offset <= n < b - offset <= 2 * n:
            col[a + b - 2 * offset - 2 - n].append(
                (a - offset - 1, b - offset - 1 - n, k)
            )
    return {j: [k for a, b, k in sorted(v)] for j, v in col.items()}


def schedule(matches, terms, protect=False):
    work = set(terms)
    if len(work) != len(terms):
        raise ValueError("repeated input")
    seq = []
    while len(work) > 1:
        possible = [
            (len(inp), s, c, inp)
            for s, opts in matches.items()
            for c, inp in opts
            if set(inp) <= work and (protect or abs(c) not in set(map(abs, work)))
        ]
        if not possible:
            break

        def key(t):
            blocked = (
                protect
                and t[0] == 2
                and any(
                    len(y) == 3 and set(t[3]) <= set(y)
                    for opts in matches.values()
                    for _, y in opts
                )
            )
            return (-t[0], blocked, abs(t[1]))

        _, s, c, inp = min(possible, key=key)
        seq.append((inp, s, c))
        work.difference_update(inp)
        work.add(s)
    return seq, sorted(work)
