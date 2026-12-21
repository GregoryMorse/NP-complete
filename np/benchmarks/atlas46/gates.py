"""Discharge candidate adders on the original gate CNF, with local helpers."""

from itertools import product

from .transport import Proof


class Auxiliary(Proof):
    def __init__(self, n, rs, out):
        super().__init__(n, rs, out)
        from .circuit import parse

        self.gates = parse(rs)
        self.n0 = n
        self.ids = list(range(len(rs) + 1))
        self.alias = {0: -self.one}
        self.cache = {}
        self.learn(self.base[0])

    def learn(self, item):
        i, r = item
        j = len(self.ids)
        self.ids.append(i)
        self.orig.db.append(r)
        for x in r:
            self.orig.occ[x].append(j)
        if len(r) == 1:
            self.orig.units.append(j)
        return item

    def claim(self, r, pivots=()):
        h = self.orig.proof(r)
        if h:
            return self.learn(self.emit(r, [self.ids[i] for i in h], "gate"))
        if not pivots:
            raise ValueError(("unproved gate", r))
        x, *tail = pivots
        if abs(x) in map(abs, r):
            return self.claim(r, tail)
        a = self.claim((*r, x), tail)
        b = self.claim((*r, -x), tail)
        return self.learn(self.emit(r, [a[0], b[0]], "gate"))

    def define(self, xs, fun):
        z = self.fresh()
        opp = {z: [], -z: []}
        for vals in product(range(2), repeat=len(xs)):
            lit = z if fun(*vals) else -z
            r = self.simple((lit,) + tuple(-x if b else x for x, b in zip(xs, vals)))
            if r is None:
                continue
            i, _ = self.learn(self.emit(r, [-j for j in opp[-lit]], "definition"))
            opp[lit].append(i)
        return z

    def name(self, x):
        if 0 < abs(x) <= self.n0:
            return x
        return self.alias[x]

    def prep(self, xs, s, c):
        inp = tuple(map(self.name, xs))
        for bit, x in enumerate((s, c)):
            if x > self.n0 and x not in self.alias:
                self.alias[x] = self.define(
                    inp, lambda *vs, bit=bit: (sum(vs) >> bit) & 1
                )
        lo, hi = self.name(s), self.name(c)
        table = []
        for vals in product(range(2), repeat=len(xs)):
            base = tuple(-x if b else x for x, b in zip(inp, vals))
            for bit, x in enumerate((lo, hi)):
                r = self.simple((*base, x if (sum(vals) >> bit) & 1 else -x))
                if r is not None:
                    table.append(self.claim(r, self.pivots(xs, s, c, bit)))
        self.cache[inp, lo, hi] = table
        return inp, lo, hi

    def compressor(self, xs, s, c):
        return self.cache[xs, s, c]

    def pivots(self, xs, s, c, bit):
        # Two optimized cones require extra local case splits.
        if c == 1385:
            return (1, 2, 17, 18)
        if s == -1705:
            return (1694, 1695, 1697, 1628, 1692, 1571, 1574, 1569, 1629)
        return ()

    def prepare(self, b, pp, left, right):
        for j in range(20, 28, 2):
            self.alias[b[j][-1]] = self.one
        for a, x in enumerate(pp[1]):
            self.alias[x] = self.define((1 + a, 18 - a), lambda u, v: u & v)
        for plan, top, v in (left, right):
            for j, seq in enumerate(plan, 1):
                if v == 1379 and j in [4, 8, 16, 24, 26]:
                    cp = {4: -100, 8: -251, 16: -779, 24: -1277, 26: -1354}
                    x, y = (
                        next(t for t in seq[-1][0] if t > self.n0),
                        {4: 95, 8: 196, 16: 768, 24: 1266, 26: 1314}[j],
                    )
                    z = cp[j]
                    stop = max([h for h in cp if h < j] + [2])
                    pivots = [
                        a
                        for prev in reversed(plan[stop - 1 : j - 1])
                        for a in prev[-1][0]
                        if abs(a) <= self.n0
                    ]
                    if stop > 2:
                        pivots.insert(0, cp[stop])
                    u = self.name(x)
                    for r in [(-u, -y), (-u, z), (-y, z), (u, y, -z)]:
                        self.claim(r, pivots)
                for cell in seq:
                    self.prep(*cell)
            if v == 1379:
                self.claim((-1348, -1355), (1317, 1347))
            plan.append(self.top(top, v))
        # One lost Booth bit and its sign correction produce wire 33 and carry 35.
        self.alias[4000] = self.define((33, 18), lambda a, b: a ^ b)
        self.prep((4000, 18), 33, 35)
        left[0].insert(0, [((4000, 18), 33, 35)])
        right[0].insert(0, [])

    def top(self, terms, target):
        # The compared bit needs only XORs. Pair along the actual output cone.
        todo = list(terms)
        seq = []
        outputs = (
            [1363, 1369, 1372, 1373, 1374, 1376, 1377, 1378, 1379]
            if target == 1379
            else [2899, 2900, 2908, 2910, 2911, 2917, 2918, 2919, 2924, 2925]
        )
        for s in outputs:
            if target == 1379 and abs(s) == 1378:
                a, b, s = 1348, 1355, -1378
            else:
                r = self.gates[abs(s)]
                a, b = [next(x for x in todo if abs(x) == abs(z)) for z in r[1:]]
                if (a < 0) ^ (b < 0) ^ (r[0] == "xnor"):
                    s = -abs(s)
                else:
                    s = abs(s)
            todo.remove(a)
            todo.remove(b)
            todo.append(s)
            cell = ((a, b), s, 5000 + abs(s))
            self.prep(*cell)
            seq.append(cell)
        if todo != [target]:
            raise ValueError(("top", todo))
        return seq
