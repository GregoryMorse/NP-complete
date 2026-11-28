"""Functional one-hot/binary graph maps with a factored size frontier."""

from collections import Counter

from np.families.graph_maps import relation_tags, support_rows

from .binary_domains import upper_bound_clauses
from .exact_one import emit as exactly_one


def plan(
    p,
    backend,
    *,
    width_three=False,
    domain_encoding="direct",
    relation_encoding="forbidden",
):
    n, h = p.pattern.nvertices, p.host.nvertices
    if type(domain_encoding) is int:
        if not 0 <= domain_encoding <= n:
            raise ValueError("counter quota must lie between zero and pattern order")
        counter_quota = domain_encoding
    elif domain_encoding in ("direct", "compact", "binary"):
        counter_quota = n if domain_encoding == "compact" else 0
    else:
        raise ValueError(
            "domain encoding must be direct, compact, binary or a counter quota"
        )
    tags = relation_tags(p)
    counts = Counter("".join(str(int(x)) for x in tag[:2]) for _, _, tag in tags)
    if isinstance(relation_encoding, dict):
        if any(
            key not in ("00", "01", "10", "11")
            or type(q) is not int
            or not 0 <= q <= counts[key]
            for key, q in relation_encoding.items()
        ):
            raise ValueError("support quotas require binary arc tags and valid counts")
    elif relation_encoding not in ("forbidden", "supports"):
        raise ValueError("relation encoding must be forbidden, supports or tag quotas")

    def constant(truth, witness):
        c = backend(0, constant=False, width_three=width_three)
        if not truth:
            c.clause(())
        return c, lambda w: (), lambda w: witness

    if n == 0:
        return constant(True, ())
    if h == 0 or p.injective and n > h:
        return constant(False, ())
    if h == 1:
        return constant(not p.pattern.edges, (0,) * n)
    relations = {tag: support_rows(p, tag) for _, _, tag in tags}
    if any(not any(rows) for rows in relations.values()):
        return constant(False, ())
    if domain_encoding == "binary":
        return binary_plan(p, backend, width_three, relation_encoding, tags, relations)
    c = backend(n * h, constant=False, width_three=width_three)
    var = lambda v, a: 1 + v * h + a
    for v in range(n):
        block = tuple(var(v, a) for a in range(h))
        exactly_one(c, block, compact=v < counter_quota)
    seen = Counter()
    for i, j, tag in tags:
        rows = relations[tag]
        q = sum(mask.bit_count() for mask in rows)
        forbidden = h * h - q
        key = "".join(str(int(x)) for x in tag[:2])
        use = (
            (seen[key] < relation_encoding.get(key, 0))
            if isinstance(relation_encoding, dict)
            else relation_encoding == "supports"
        )
        seen[key] += 1
        if not forbidden:
            continue
        split = max(q - 3, 0) if width_three else 0
        # Omit support forms that are worse in variables, clauses AND literals.
        useful = not (
            forbidden <= 3 * q + 1 + 3 * split and 2 * forbidden <= 8 * q + 6 * split
        )
        if use and useful:
            support = tuple(
                c.and_gate(var(i, a), var(j, b))
                for a, mask in enumerate(rows)
                for b in range(h)
                if mask & (1 << b)
            )
            c.clause(support)
        else:
            for a, mask in enumerate(rows):
                for b in range(h):
                    if not mask & (1 << b):
                        c.clause((-var(i, a), -var(j, b)))

    def encode(w):
        return tuple(a == image for image in w for a in range(h))

    def decode(w):
        return tuple(next(a for a in range(h) if w[v * h + a]) for v in range(n))

    return c, encode, decode


def binary_plan(p, backend, width_three, relation_encoding, tags, relations):
    n, h = p.pattern.nvertices, p.host.nvertices
    bits = (h - 1).bit_length()
    c = backend(n * bits, constant=False, width_three=width_three)
    var = lambda v, j: 1 + v * bits + j
    for v in range(n):
        for clause in upper_bound_clauses(tuple(var(v, j) for j in range(bits)), h - 1):
            c.clause(clause)
    seen = Counter()
    for i, j, tag in tags:
        rows = relations[tag]
        q = sum(mask.bit_count() for mask in rows)
        f = h * h - q
        key = "".join(str(int(x)) for x in tag[:2])
        use = (
            seen[key] < relation_encoding.get(key, 0)
            if isinstance(relation_encoding, dict)
            else relation_encoding == "supports"
        )
        seen[key] += 1
        if not f:
            continue
        sf = max(2 * bits - 3, 0) if width_three else 0
        sg = max(2 * bits - 2, 0) if width_three else 0
        sc = max(q - 3, 0) if width_three else 0
        forbidden = (f * sf, f * (1 + 3 * sf), f * (2 * bits + 6 * sf))
        supports = (
            q * (1 + sg) + sc,
            q * (2 * bits + 1 + 3 * sg) + 1 + 3 * sc,
            q * (6 * bits + 2 + 6 * sg) + 6 * sc,
        )
        if all(a <= b for a, b in zip(forbidden, supports)):
            use = False
        elif all(a <= b for a, b in zip(supports, forbidden)):
            use = True
        selected = []
        for a, mask in enumerate(rows):
            for b in range(h):
                allowed = bool(mask & (1 << b))
                if allowed != use:
                    continue
                mismatch = tuple(
                    -var(i, k) if a & (1 << k) else var(i, k) for k in range(bits)
                )
                mismatch += tuple(
                    -var(j, k) if b & (1 << k) else var(j, k) for k in range(bits)
                )
                if use:
                    selected.append(-c.or_gate(mismatch))
                else:
                    c.clause(mismatch)
        if use:
            c.clause(tuple(selected))

    def encode(w):
        return tuple(bool(a & (1 << k)) for a in w for k in range(bits))

    def decode(w):
        return tuple(
            sum(int(w[v * bits + k]) << k for k in range(bits)) for v in range(n)
        )

    return c, encode, decode
