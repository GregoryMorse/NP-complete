"""Streaming LRAT for column-count transport across unlike compressor trees."""

from collections import Counter
from itertools import product

from np.benchmarks.atlas44.original import Original


def rup(row, db):
    false = set(row)
    hints = []
    pending = db
    while True:
        remain = []
        propagated = False
        for i, r in pending:
            rest = [x for x in r if x not in false]
            if not rest:
                return hints + [i]
            if len(rest) > 1:
                remain.append((i, r))
            elif -rest[0] not in false:
                false.add(-rest[0])
                hints.append(i)
                propagated = True
        if not propagated:
            return []
        pending = remain


class Proof:
    def __init__(self, n, rows, out):
        self.n, self.last = n, len(rows)
        self.orig = Original(rows)
        self.output = out
        self.stats = Counter()
        self.one = self.fresh()
        self.base = [self.emit((self.one,), (), "definition")]

    def fresh(self):
        self.n += 1
        return self.n

    def emit(self, r, h, kind="derived"):
        if not h and kind != "definition":
            raise ValueError("empty RUP")
        self.last += 1
        self.output.write(" ".join(map(str, (self.last, *r, 0, *h, 0))) + "\n")
        self.stats[kind] += 1
        return self.last, r

    def simple(self, row):
        r = tuple(dict.fromkeys(x for x in row if x != -self.one))
        if self.one in r or any(-x in r for x in r):
            return None
        return r

    def raw(self, r):
        h = self.orig.proof(r)
        if not h:
            raise ValueError(("input claim is not RUP", r))
        return self.emit(r, h, "original")

    def prove(self, row, db, pivots=()):
        """Only local pivots. A failed leaf aborts the whole certificate."""

        def solve(r, k):
            h = rup(r, db)
            if h:
                return self.emit(r, h)
            while k < len(pivots) and abs(pivots[k]) in map(abs, r):
                k += 1
            if k == len(pivots):
                raise ValueError(("incomplete inference", r, db[:8]))
            x = pivots[k]
            left = solve((*r, x), k + 1)
            right = solve((*r, -x), k + 1)
            return self.emit(r, (left[0], right[0]))

        r = self.simple(row)
        return [] if r is None else [solve(r, 0)]

    def equal(self, a, b, db, pivots=()):
        return self.prove((-a, b), db, pivots) + self.prove((a, -b), db, pivots)

    def compressor(self, xs, s, c):
        table = []
        for vals in product(range(2), repeat=len(xs)):
            r = tuple(-x if b else x for x, b in zip(xs, vals))
            for j, z in enumerate((s, c)):
                table.append(self.raw((*r, z if (sum(vals) >> j) & 1 else -z)))
        return table


class Layer:
    """ports[t-1] means count >= t. A step shifts by x in {0,1}."""

    def __init__(self, p, x=None):
        self.p, self.x = p, x
        self.ports, self.rules = [], {}

    def pin(self, t):
        if t <= 0:
            return self.p.one
        return self.ports[t - 1] if t <= len(self.ports) else -self.p.one

    def around(self, t, k=1):
        return [r for j in range(t - k + 1, t + 1) for r in self.rules.get(j, ())]

    def doubled(self):
        # No new variables. The second copy uses the very same wire.
        d = Layer(self.p)
        d.ports = [z for z in self.ports for _ in range(2)]
        return d

    def extend(self, x, old=None, local=None, pivots=()):
        p = self.p
        step = Layer(p, x)
        for t in range(1, len(self.ports) + 2):
            z = old.pin(t) if old else p.fresh()
            step.ports.append(z)
            rules = step.rules[t] = []
            for sel, y in ((x, self.pin(t)), (-x, self.pin(t - 1))):
                for a, b in ((z, y), (-z, -y)):
                    r = p.simple((a, sel, -b))
                    if r is None:
                        continue
                    if old:
                        # Keep the old result ports so no suffix is rebuilt.
                        rules.extend(p.prove(r, local(t), pivots))
                    else:
                        h = [-i for i, prior in rules if prior[0] == -a]
                        rules.append(p.emit(r, h, "definition"))
        return step


def arrange(p, layers, order, prefix=None):
    if prefix is None:
        prefix = Layer(p)
    for i, x in enumerate(order):
        at = next(j for j in range(i, len(layers)) if layers[j].x == x)
        while at > i:
            a, b = layers[at - 1 : at + 1]
            before = prefix if at == 1 else layers[at - 2]
            u = before.extend(b.x)

            def swap(t, a=a, b=b, u=u):
                return a.around(t, 2) + b.around(t) + u.around(t, 2)

            v = u.extend(a.x, b, swap, (a.x, b.x))
            layers[at - 1 : at + 1] = [u, v]
            p.stats["swaps"] += 1
            at -= 1


def transform(p, layers, seq):
    """Sort just the next compressor's inputs to the front of the pending list."""
    carries = []
    prefix = Layer(p)
    for xs, s, c in seq:
        arrange(p, layers, xs, prefix)
        table = p.compressor(xs, s, c)
        carry = (carries[-1] if carries else Layer(p)).extend(c)
        carries.append(carry)
        prefix = carry.doubled()
        block = layers[: len(xs)]

        def fold(t, table=table, block=block, carry=carry):
            db = list(table)
            for i, layer in enumerate(block):
                db.extend(layer.around(t, len(block) - i))
            db.extend(carry.around((t + 1) // 2, 2))
            return db

        low = prefix.extend(s, block[-1], fold, xs)
        layers[: len(xs)] = [low]
        p.stats["half" if len(xs) == 2 else "full"] += 1
    if len(layers) != 1:
        raise ValueError("unreduced column")
    return layers[0], carries


def terminal(p, left, right, links):
    """Equal totals imply equal parity and equal carry counts, including padding."""
    a, ca = left
    b, cb = right
    u = ca[-1] if ca else Layer(p)
    v = cb[-1] if cb else Layer(p)
    carry_links = {}
    for t in range(1, max(len(u.ports), len(v.ports)) + 1):
        db = a.around(2 * t) + b.around(2 * t) + links.get(2 * t, [])
        carry_links[t] = p.equal(u.pin(t), v.pin(t), db, (a.x, b.x))
    db = [
        r
        for group in (a.rules, b.rules, links, carry_links)
        for part in group.values()
        for r in part
    ]
    bits = p.equal(a.x, b.x, db)
    return (ca, cb), carry_links, bits


def column(p, initial, pairs, plans):
    (left, right), links = initial
    for x, y in pairs:
        eq = [] if x == y else [p.raw((-x, y)), p.raw((x, -y))]
        a = (left[-1] if left else Layer(p)).extend(x)
        b = (right[-1] if right else Layer(p)).extend(y)
        left.append(a)
        right.append(b)
        prev, links = links, {}
        for t in range(1, max(len(a.ports), len(b.ports)) + 1):
            db = a.around(t) + b.around(t) + eq + prev.get(t, []) + prev.get(t - 1, [])
            links[t] = p.equal(a.pin(t), b.pin(t), db, (x,))
    return terminal(
        p, transform(p, left, plans[0]), transform(p, right, plans[1]), links
    )
