"""Census of same-label pair-local arc rules through order six."""

import json
from itertools import combinations
from math import comb

from np.graphs import Graph, brute_cycles
from np.optimality.memory import limit_memory


def census(n):
    edges = tuple(combinations(range(n), 2))
    directions = {(u, v): 1 << (2*i + direction)
                  for i, pair in enumerate(edges)
                  for direction, (u, v) in enumerate((pair, pair[::-1]))}
    worlds = []
    for order in brute_cycles(Graph(n, edges, directed=False)):
        arcs = tuple(zip(order, order[1:] + order[:1], strict=True))
        worlds.append((sum(directions[u, v] for u, v in arcs),
                       sum(directions[v, u] for u, v in arcs)))

    decision, exact, recovery = 0, 0, 0
    best_decision, best_exact, best_recovery = None, None, None

    def add(pair, mask):
        nonlocal decision, exact, recovery, best_decision, best_exact, best_recovery
        if pair < len(edges):
            first = 1 << (2*pair)
            add(pair+1, mask | first)
            add(pair+1, mask | (first << 1))
            add(pair+1, mask | (3*first))
            return
        unique, doubled = True, True
        for forward, reverse in worlds:
            fwd, rev = mask & forward == forward, mask & reverse == reverse
            if not (fwd or rev):
                return
            unique &= fwd != rev
            doubled &= fwd and rev
        arcs = mask.bit_count()
        decision += 1
        best_decision = arcs if best_decision is None else min(best_decision, arcs)
        if unique:
            exact += 1
            best_exact = arcs if best_exact is None else min(best_exact, arcs)
        if doubled:
            recovery += 1
            best_recovery = arcs if best_recovery is None else min(best_recovery, arcs)

    add(0, 0)
    return [n, 3**len(edges), decision, exact, recovery, best_decision, best_exact, best_recovery]


def checked_census():
    exact_rules = {3: 14, 4: 32, 5: 20, 6: 0}
    rows = []
    for n in range(3, 7):
        m = comb(n, 2)
        decisions = 1 + 2*m + 2*n*comb(n-1, 2) + 2*comb(n, 3)
        row = census(n)
        assert row == [n, 3**m, decisions, exact_rules[n], 1,
                       2*m-3, 2*m-3 if n <= 5 else None, 2*m]
        rows.append(row)
    return rows


def main():
    limit_memory(300)
    for row in checked_census():
        print(json.dumps(row), flush=True)


if __name__ == '__main__':
    main()
