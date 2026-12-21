"""Bit-sliced, bounded-support bridges for the radix-4 rows of c7449e5b."""

from itertools import product

from .propose import propose
from .transport import Layer, arrange, terminal, transform


def end(p, chain):
    return chain[-1] if chain else Layer(p)


def consume(p, chain, xs):
    # Reorder only the unconsumed suffix. The last ports stay fixed.
    order = [z.x for z in chain]
    for x in xs:
        order.remove(x)
    arrange(p, chain, order + list(xs))
    tail = chain[len(order) :]
    del chain[len(order) :]
    return tail


def append(p, chain, xs):
    result = []
    for x in xs:
        z = end(p, chain).extend(x)
        chain.append(z)
        result.append(z)
    return result


def exchange(p, chains, links, before, after, controls):
    """Replace two suffixes when their changes in count agree pointwise."""
    old = [consume(p, c, xs) for c, xs in zip(chains, before)]
    new = [append(p, c, xs) for c, xs in zip(chains, after)]
    # For a fixed local assignment, each threshold on either side refers
    # to an old threshold shifted by exactly the same signed amount.
    pins = {abs(x) for group in (before, after) for side in group for x in side}
    pins.discard(p.one)
    ins = tuple(sorted(controls))
    table = []
    for vals in product(range(2), repeat=len(ins)):
        fixed = dict(zip(ins, vals))
        block = tuple(-x if b else x for x, b in zip(ins, vals))
        for x in sorted(pins - set(ins)):
            for y in (x, -x):
                clause = (*block, y)
                if p.orig.proof(clause):
                    fixed[x] = int(y > 0)
                    table.append(p.claim(clause))
                    break
            else:
                raise ValueError(("undetermined pin", x, ins))
        fixed[p.one] = 1

        def count(xs, fixed=fixed):
            return sum(fixed[abs(x)] ^ (x < 0) for x in xs)

        if count(after[0]) - count(before[0]) != count(after[1]) - count(before[1]):
            raise ValueError(("invalid exchange", before, after, fixed))
    ends = [end(p, c) for c in chains]
    out = {}
    for t in range(1, max(len(e.ports) for e in ends) + 1):
        db = list(table)
        low = t - max(map(len, after))
        high = t + max(map(len, before))
        for k in range(low, high + 1):
            db.extend(links.get(k, ()))
        for part in new:
            for i, z in enumerate(part):
                db.extend(z.around(t, len(part) - i))
        for part in old:
            for i, z in enumerate(part):
                db.extend(z.around(t + i + 1, i + 2 + max(map(len, after))))
        out[t] = p.equal(ends[0].pin(t), ends[1].pin(t), db, ins)
    return out


def separate(p, chain, padding, seq):
    order = [z.x for z in chain]
    for x in padding:
        order.remove(x)
        order.remove(x)
    arrange(p, chain, order + [x for x in padding for _ in range(2)])
    pending = chain[: len(order)]
    plan = [(tuple(map(p.name, xs)), p.name(s), p.name(c)) for xs, s, c in seq]
    if -p.one in order:
        # A disjoint pair had a constant zero carry. Retain the zero
        # channel so the following thresholds can reuse their old ports.
        s = plan[-1][1]
        p.cache[(s, -p.one), s, -p.one] = []
        plan.append(((s, -p.one), s, -p.one))
    low, carries = transform(p, pending, plan)
    rest = chain[len(order) :]
    for j, x in enumerate(padding):
        a, b = rest[2 * j : 2 * j + 2]
        c = end(p, carries).extend(x)

        def local(t, low=low, a=a, b=b, c=c):
            return (
                low.around(t, 3)
                + a.around(t, 2)
                + b.around(t)
                + c.around((t + 1) // 2, 2)
            )

        low = c.doubled().extend(low.x, b, local, (x, low.x))
        carries.append(c)
    return low, carries


def groups(p, digits, pp):
    """For each column provide (old corrections, addends, new corrections, basis)."""

    def a(j):
        return j + 1 if 0 <= j < 16 else None

    def prod(i, j):
        if not (a(j) and 0 <= i < 16):
            return []
        return [p.name(pp[i + j][j - max(0, i + j - 15)])]

    def compact(*xs):
        return [x for x in xs if x]

    def carry(k, j):
        if not a(j):
            return []
        if not k:
            return [p.define((a(j), 17, 18), lambda x, m, n: x & m & n)]
        return [
            p.define(
                (a(j), 16 + k, 17 + k, 18 + k), lambda x, l, m, n: x & (l + m + n >= 2)
            )
        ]

    # reg[k] holds the transfer bit from the preceding column.
    reg = {}
    for t in range(28):
        active = []
        for k in range(0, 16, 2):
            j = t - k
            if j < 0 or t >= max(19, k + 17):
                continue
            n = k + 18
            # R is a carry of the recoded digit. U arrives from the
            # preceding digit's high-bit product W in the last column.
            prev = reg.get(k, [])
            u = prod(k - 1, j)
            v = prod(k, j)
            w = prod(k + 1, j - 1)
            r = carry(k, j)
            reg[k] = r
            z = p.name(4000) if t == 0 else digits[t, k]
            before = ([n] if j else [], prev + u)
            added = (v + w, [z] + ([n] if not j else []))
            pads = ([n], r + w)
            controls = compact(a(j - 1), a(j), 16 + k if k else None, 17 + k, n)
            active.append((before, added, pads, controls))
        if t >= 16:
            u = prod(15, t - 16)
            active.append((([], u), ([], u), ([], []), [a(t - 16), 32]))
        if t >= 19:
            # At 19 two sign extensions terminate. Then a sign flips
            # on odd columns, and an explicit one appears on even ones.
            signs = [18, 20] if t == 19 else ([t + 1] if t % 2 else [])
            before = ([p.one] * (t > 19) + signs, [])
            added = ([], [-x for x in signs] if signs else [p.one])
            active.append((before, added, ([p.one], []), signs))
        yield active


def compile_proof(p, rs):
    b, pp, left, right, digits = propose(rs)
    p.prepare(b, pp, left, right)
    chains, links = ([], []), {}
    log = []
    for t, group in enumerate(groups(p, digits, pp)):
        start = p.last
        pads = ([], [])
        for prev, add, new, ins in reversed(group):
            after = [
                bits + [x for x in tail for _ in range(2)]
                for bits, tail in zip(add, new)
            ]
            links = exchange(p, chains, links, prev, after, ins)
            for dst, src in zip(pads, new):
                dst.extend(src)
        sides = [
            separate(p, c, pad, cone[0][t])
            for c, pad, cone in zip(chains, pads, (right, left))
        ]
        chains, links, bits = terminal(p, *sides, links)
        log.append(
            {
                "column": t,
                "steps": p.last - start,
                "output": [s[0].x for s in sides],
                "bit_ids": [i for i, _ in bits],
                "width": list(map(len, chains)),
            }
        )
        print(log[-1], flush=True)
    miter = [(i, r) for i, r in enumerate(rs, 1) if -2926 in r or r == (2926,)]
    p.prove((), bits + miter, (1379,))
    return log
