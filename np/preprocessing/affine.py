"""Readable SAT-only proposals using information sets on a recovered XOR network.

This prototype and the C++ implementation share a recognition rule, but use
different propagation, completion and sampling code. A miss means UNKNOWN.
"""
from collections import Counter, defaultdict
from random import Random

from np.model import CNF, Assignment


def equations(p: CNF):
    """Forbid an entire parity class by the signs of distinct clauses."""
    table = defaultdict(set)
    for row in p.clauses:
        if 1 <= len(row) <= 3 and len(set(map(abs, row))) == len(row):
            ordered = sorted(row, key=abs)
            table[tuple(map(abs, ordered))].add(tuple(x < 0 for x in ordered))
    for support, patterns in sorted(table.items()):
        for bit in (0, 1):
            if sum(sum(pattern) % 2 == bit for pattern in patterns) == 1 << (len(support)-1):
                yield support, bit ^ 1


def recover(p: CNF):
    """Map variable numbers to (linear mask, constant) and propose soft equations."""
    # The graph certificate module needs exact raw clauses. Normalize only
    # for the SAT proposal, never for the shared equations() extractor.
    p = CNF(p.nvars, tuple(tuple(dict.fromkeys(row)) for row in p.clauses))
    eqs = list(equations(p))
    counts = Counter(i for xs, _ in eqs if len(xs) == 3 for i in xs)
    fixed = {support[0] for support, _ in eqs if len(support) == 1}
    sources = sorted(i for i, n in counts.items() if n >= 4 and i not in fixed)
    if not 1 <= len(sources) <= 64:
        return (), {}, []
    forms = {v: (1 << i, 0) for i, v in enumerate(sources)}
    while True:
        size = len(forms)
        for xs, bit in eqs:
            missing = [v for v in xs if v not in forms]
            if len(missing) != 1:
                continue
            mask = 0
            for v in xs:
                m, b = forms.get(v, (0, 0))
                mask ^= m
                bit ^= b
            forms[missing[0]] = mask, bit
        if size == len(forms):
            break

    degree, binary, signs = Counter(), defaultdict(list), defaultdict(set)
    for row in p.clauses:
        if all(abs(l) in forms for l in row):
            continue
        if any(forms.get(abs(l)) == (0, int(l > 0)) for l in row):
            continue
        for l in row:
            degree[abs(l)] += 1
            signs[abs(l)].add(l < 0)
            if len(row) == 2:
                binary[abs(l)].append(int(l < 0))
    frontier = {v for v,(mask,_) in forms.items()
                if mask and binary[v] and (len(signs[v]) == 1 or
                                          (degree[v] <= 2 and len(binary[v]) == 1))}
    # A running sum can feed the next gate as well as being the result
    # of the preceding one. Count incidence in the induced XOR network.
    depth = Counter(i for xs,_ in eqs if len(xs)==3 and set(xs) <= frontier for i in xs)
    leaves = {i for i in frontier if depth[i] <= 1}
    obs = leaves if len(leaves) >= len(sources) else frontier
    vote = sum(1 if len(signs[v]) == 1 else -1 for v in frontier if degree[v] > 1)
    soft = []
    for v in sorted(obs):
        pure = vote >= 0 if degree[v] == 1 else len(signs[v]) == 1
        soft.append((forms[v][0], forms[v][1] ^ binary[v][0] ^ pure))
    return sources, forms, soft


def fit(soft, width, rng):
    """Solve a randomly chosen independent subsystem by GF(2) elimination."""
    basis = {}
    for mask, bias in rng.sample(soft, len(soft)):
        while mask:
            i = mask.bit_length() - 1
            if i not in basis:
                basis[i] = mask, bias
                break
            m, b = basis[i]
            mask ^= m
            bias ^= b
        if len(basis) == width:
            break
    x = rng.getrandbits(width)
    for i, (mask, bias) in sorted(basis.items()):
        x ^= (((x & mask).bit_count() & 1) ^ bias) << i
    return x


def complete(p, forms, word):
    values = {v: ((mask & word).bit_count() & 1) ^ bit for v, (mask, bit) in forms.items()}
    while True:
        size = len(values)
        for row in p.clauses:
            if any(values.get(abs(l)) == (l > 0) for l in row):
                continue
            rest = {l for l in row if abs(l) not in values}
            if not rest:
                return None
            if len(rest) == 1:
                last = rest.pop()
                values[abs(last)] = int(last > 0)
        if len(values) == size:
            model = tuple(bool(values.get(i)) for i in range(1, p.nvars+1))
            return model if p.accepts(model) else None


def propose(p: CNF, *, seed=0, trials=4096) -> Assignment | None:
    sources, forms, soft = recover(p)
    if not sources or not len(sources) <= len(soft) <= 512:
        return None
    rng = Random(seed)
    best, ties = len(soft)+1, 0
    for _ in range(trials):
        x = fit(soft, len(sources), rng)
        error = sum(((mask & x).bit_count() & 1) ^ b for mask, b in soft)
        if error < best:
            best, ties = error, 0
        if error == best and ties < 3:
            ties += 1
            model = complete(p, forms, x)
            if model is not None:
                return model
    return None
