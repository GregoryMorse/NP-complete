"""Separate structural and simulation census. No simulation as a proof rule."""

import json
from collections import Counter
from itertools import product
from pathlib import Path

from .circuit import cases, cone, parse, rows
from .propose import pack, sim


def inspect(i):
    rs = rows(i)
    dag = parse(rs)
    n = 16 if i == 1 else 13
    out = (1379, 2925) if i == 1 else (-1230, -3090)
    cones = [cone(dag, v) for v in out]
    pins = set().union(*(s - set(dag) for s in cones))
    pairs = {frozenset(r) for r in rs if len(r) == 2}
    aliases = [
        (a, b)
        for a, b in product(sorted(pins), repeat=2)
        if a < b and frozenset((-a, b)) in pairs and frozenset((a, -b)) in pairs
    ]
    expected = [] if i == 1 else [(k, k + 1820) for k in range(1, 27)]
    if aliases != expected:
        raise ValueError("input identification")
    canon = {b: a for a, b in aliases}

    def coordinates(scope):
        hits = set()
        for k in scope & dag.keys():
            op, a, b = dag[k]
            a, b = canon.get(a, a), canon.get(b, b)
            if op == "and" and 1 <= a <= n < b <= 2 * n:
                hits.add((a - 1, b - n - 1))
        return hits

    pp = list(map(coordinates, cones))
    data, _rev, samples = sim(dag, n)

    def value(x, signed):
        return x - (signed * (x >> (n - 1)) << n)

    matches = []
    for sa, sb in product(range(2), repeat=2):
        ps = [value(a, sa) * value(b, sb) for a, b in samples]
        for j in range(2 * n):
            sig = pack((p >> j) & 1 for p in ps)
            if all(sig == data[v] for v in out):
                matches.append([sa, sb, j])
    return {
        "gbd": cases[i]["gbd"],
        "n": cases[i]["n"],
        "m": len(rs),
        "primary_wires": len(pins),
        "input_aliases": len(aliases),
        "operands": [n, n],
        "gates": dict(Counter(g[0] for g in dag.values())),
        "units": [r[0] for r in rs if len(r) == 1],
        "output_literals": out,
        "cone_sizes": list(map(len, cones)),
        "shared_internal": len(cones[0] & cones[1] & dag.keys()),
        "direct_products": list(map(len, pp)),
        "shared_coordinates": len(pp[0] & pp[1]),
        "samples": len(samples),
        "signedness_and_bit_matches": matches,
    }


if __name__ == "__main__":
    result = [inspect(i) for i in [111, 1]]
    print(result)
    Path(__file__).with_name("cones.json").write_text(
        json.dumps(result, indent=2) + "\n"
    )
