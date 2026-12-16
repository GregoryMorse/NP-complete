"""Independent stress cases for structure recovery. No case IDs reach the solver."""
from random import Random
from itertools import combinations

from np.circuits import CircuitCNF
from np.model import CNF


def disguise(p, seed):
    rng = Random(seed)
    ids = list(range(1, p.nvars + 1))
    rng.shuffle(ids)
    labels = [i if rng.randrange(2) else -i for i in ids]
    rows = []
    for c in p.clauses:
        row = [labels[abs(i)-1] * (1 if i > 0 else -1) for i in c]
        rng.shuffle(row)
        rows.append(tuple(row))
    rng.shuffle(rows)
    return CNF(p.nvars, tuple(rows))


def noisy_parities(width, errors, seed):
    """Sample a new noisy system, then encode with an independently built ripple counter."""
    rng = Random(seed)
    p = CircuitCNF(width)
    data = rng.getrandbits(width)
    count = 2*width
    noise = set(rng.sample(range(count),errors))
    acc = [p.false] * count.bit_length()
    for i in range(count):
        mask = rng.randrange(1,1 << width)
        label = ((mask & data).bit_count() & 1) ^ (i in noise)
        xs = [j+1 for j in range(width) if mask >> j & 1]
        rng.shuffle(xs)
        signal = xs[0]
        for x in xs[1:]:
            signal = p.xor_gate(signal,x)
        carry = -signal if label else signal
        for k,previous in enumerate(acc):
            acc[k] = p.xor_gate(previous,carry)
            if k+1 < len(acc):
                carry = p.and_gate(previous,carry)
    p.at_most_constant(acc,errors)
    instance = p.finish()
    witness = p.evaluate(tuple(bool(data >> i & 1) for i in range(width)))
    if not instance.accepts(witness):
        raise ValueError("invalid generated parity fixture")
    return disguise(instance,seed ^ 0x5A5A)


def assignment(domains, *, exact=False):
    """One variable per allowed choice. Empty domains are legal."""
    offset, rows, columns = 0, [], {}
    for domain in domains:
        row = tuple(range(offset+1,offset+len(domain)+1))
        offset += len(row)
        rows.append(row)
        if exact:
            rows.extend((-a,-b) for a,b in combinations(row,2))
        for column, var in zip(domain,row):
            columns.setdefault(column, []).append(var)
    for choices in columns.values():
        rows.extend((-a,-b) for a,b in combinations(choices,2))
    return CNF(offset,tuple(rows))
