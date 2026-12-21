"""Untrusted, layout-specific arithmetic proposals for c7449e5b."""

from collections import defaultdict
from itertools import combinations
from random import Random

from .circuit import cells, cone, parse, products, schedule


def pack(gen):
    return sum(int(x) << i for i, x in enumerate(gen))


def sim(dag, n):
    rng = Random(42)
    pairs = [(2**n - 1, 2**n - 1), (2**n - 1, 1), (2**n - 1, 2**n - 2)] + [
        (rng.randrange(2**n), rng.randrange(2**n)) for _ in range(4096)
    ]
    mask = (1 << len(pairs)) - 1
    data = {}

    def reg(k, z):
        data[k] = z
        data[-k] = z ^ mask

    for j in range(2 * n):
        bit = pack((p[j // n] >> (j % n)) & 1 for p in pairs)
        reg(j + 1, bit)
        if n == 13:
            reg(j + 1821, bit)
    for k, (op, a, b) in dag.items():
        reg(
            k,
            data[a] & data[b]
            if op == "and"
            else data[a] ^ data[b] ^ (mask if op == "xnor" else 0),
        )
    rev = defaultdict(list)
    for k, x in data.items():
        rev[x].append(k)
    return data, rev, pairs


def propose(rs):
    dag = parse(rs)
    m, _ = cells(dag)
    dl = cone(dag, 1379)
    dr = cone(dag, 2925)
    d, rev, pairs = sim(dag, 16)

    def line(q, k):
        lo = (q >> (k - 1)) & 1 if k else 0
        return lo + ((q >> k) & 1) - 2 * ((q >> (k + 1)) & 1)

    def digit(k, j):
        return pack(((abs(line(b, k)) * a >> j) ^ (b >> (k + 1))) & 1 for a, b in pairs)

    def wires(w, cs):
        return [v for v in rev[w] if abs(v) in cs]

    digits = {}

    def start():
        cols = [[] for _ in range(28)]
        for k in range(0, 16, 2):
            cols[k].append(18 + k)
            for j in range(28 - k):
                if j == 0 and k == 0:
                    continue
                if k + j < 19 or j < 17:
                    digits[k + j, k] = wires(digit(k, j), dl)[0]
                    cols[k + j].append(digits[k + j, k])
                elif k + j == 19 or j == 17:
                    cols[k + j].append(-(k + 18))
        for j in range(12):
            cols[16 + j].append(wires(d[1 + j] & d[32], dl)[0])
        for j in range(20, 28, 2):
            cols[j] += [fake(mask)]
        cols[0] = []
        cols[1] += [35]
        return cols

    def show(vals, cs):
        opts = []
        for cnt in (3, 2):
            for vec in combinations(vals, cnt):
                a, b, z = [d[x] for x in vec] + [0] * (3 - cnt)
                ss = wires(a ^ b ^ z, cs)
                cc = wires((a & b) | (z & (a ^ b)), cs)
                if ss or cc:
                    opts.append((vec, ss, cc))
        return opts

    mask = 2 ** len(pairs) - 1

    # Proposal IDs above the header are placeholders, never LRAT variables.
    def fake(z):
        k = max(3000, max(d) + 1)
        d[k] = z
        d[-k] = mask ^ z
        return k

    def greedy(cols, cs):
        plans = []
        cin = []
        for j in range(1, 28):
            inp = cols[j] + cin
            if j == 27:
                tot = 0
                for z in inp:
                    tot ^= d[z]
                return plans, inp, wires(tot, cs)[0]
            if j >= 17 and cs == dr:
                wave = set(inp)
                for _ in range(32):
                    todo = [
                        (v, s[0], c[0])
                        for v, s, c in show(sorted(wave), cs)
                        if s and c and s[0] not in wave and s[0] not in v and d[c[0]]
                    ]
                    if not todo:
                        break
                    for v, s, c in todo:
                        wave.add(s)
                        if (c, v) not in m[s]:
                            m[s].append((c, v))
            # This particular cone absorbs the column-24 constant by
            # complementing a sum and sending the original bit up one.
            if j == 24 and cs == dl:
                m[1227].append((-1227, (-1227, next(x for x in inp if d[x] == mask))))
            if cs == dr:
                for v, s, c in show([x for x in inp if x in direct], cs):
                    if (
                        s
                        and c
                        and len(v) == 2
                        and not any(g == c[0] and set(y) == set(v) for g, y in m[s[0]])
                    ):
                        m[s[0]].append((c[0], v))
            seq, w = schedule(m, inp, protect=True)
            cin = [c for _, _, c in seq]
            extra = []
            while len(w) > 1:
                val = show(w, cs)
                both = [
                    (v, s[0], c[0])
                    for v, s, c in val
                    if s
                    and c
                    and s[0] not in v
                    and c[0] not in v
                    and d[c[0]]
                    and (max(map(abs, v)) < 2926 or any(d[x] == mask for x in v))
                ]
                if both:
                    v, s, c = both[0]
                elif len(w) > 3 and (
                    more := [
                        (v, s[0])
                        for v, s, c in val
                        if len(v) == 2 and s and s[0] not in v and not d[v[0]] & d[v[1]]
                    ]
                ):
                    v, s = more[0]
                    c = 0
                elif len(w) <= 3:
                    v = tuple(w)
                    a, b, z = [d[x] for x in v] + [0] * (3 - len(v))
                    ss, cc = wires(a ^ b ^ z, cs), wires((a & b) | (z & (a ^ b)), cs)
                    s = ss[0] if ss and ss[0] not in v else fake(a ^ b ^ z)
                    c = (
                        cc[0]
                        if cc and cc[0] not in v and d[cc[0]]
                        else fake((a & b) | (z & (a ^ b)))
                    )
                else:
                    break
                extra.append((v, s, c))
                w = [x for x in w if x not in v] + [s]
                if c:
                    cin.append(c)
            expected = pack((a * b >> j) & 1 for a, b in pairs)
            if len(w) != 1 or d[w[0]] != expected:
                raise ValueError((j, w))
            plans.append(seq + extra)

    booth = start()
    left = greedy(booth, dl)
    pp = products({k: g for k, g in dag.items() if k in dr}, 0, 16)
    pp[1] = [fake(d[1] & d[18]), fake(d[2] & d[17])]
    direct = {x for col in pp.values() for x in col}
    right = greedy(pp, dr)
    return booth, pp, left, right, digits
