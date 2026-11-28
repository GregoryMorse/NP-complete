"""Replay the bounded two-block clause frontiers and the graph example."""

import hashlib
import json
from itertools import combinations, product
from pathlib import Path

from np.optimality.memory import limit_memory, peak_memory
from np.research.graph_map_rectangles.rectangle_cover import check_small, pareto, rectangles, rejected


def raw_clause_catalogue(order):
    shortest = {}
    for signs in product((-1, 0, 1), repeat=2 * order):
        row = tuple(sign * var for var, sign in enumerate(signs, 1) if sign)
        area = rejected(order, [row])
        if area:
            shortest[area] = min(len(row), shortest.get(area, len(row)))
    return shortest


def one_hot_domains(order):
    rows = []
    for offset in (0, order):
        block = tuple(range(offset + 1, offset + order + 1))
        rows.append(block)
        rows.extend((-a, -b) for a, b in combinations(block, 2))
    return tuple(rows)


def exact_words(rows, variables):
    return {bits for bits in product((False, True), repeat=variables)
            if all(any(bits[abs(lit) - 1] == (lit > 0) for lit in row) for row in rows)}


def main():
    memory = limit_memory(85)
    models_checked = check_small()
    profiles = 0
    signed_clause_counts = {}
    for order in range(4):
        limit = 1 << (order * order)
        by_rectangles = {area: len(row) for area, row in rectangles(order, limit - 1)}
        by_raw_clauses = raw_clause_catalogue(order)
        assert by_rectangles == by_raw_clauses
        signed_clause_counts[order] = 3 ** (2 * order)
        for width_three in (False, True):
            for forbidden in range(limit):
                frontier = pareto(width_three, order, forbidden)
                assert frontier
                for cost, rows in frontier.items():
                    assert rejected(order, rows) == forbidden
                    assert cost == (len(rows), sum(map(len, rows)), max(map(len, rows), default=0))
                    assert not width_three or cost[2] <= 3
                profiles += 1

    order = 4
    successor = {(u, (u + 1) % order) for u in range(order)}
    forbidden_pairs = [(u, v) for u, v in product(range(order), repeat=2) if (u, v) not in successor]
    bad = sum(1 << (u * order + v) for u, v in forbidden_pairs)
    legacy = one_hot_domains(order) + tuple((-1 - u, -1 - order - v) for u, v in forbidden_pairs)
    frontier = pareto(False, order, bad)
    assert frontier == pareto(True, order, bad)
    assert set(frontier) == {(4, 8, 2)}
    best = frontier[(4, 8, 2)]
    updated = one_hot_domains(order) + best
    source = {tuple(i == u for i in range(order)) + tuple(i == v for i in range(order))
              for u, v in successor}
    assert exact_words(legacy, 2 * order) == exact_words(updated, 2 * order) == source

    def shape(rows):
        return [2 * order, len(rows), sum(map(len, rows)), max(map(len, rows))]

    root = Path(__file__).resolve().parent
    output = dict(successful=True, bounded_profiles=profiles, raw_order_two_grammar=models_checked,
                  raw_signed_clause_catalogues=signed_clause_counts, memory=memory, peak_commit_bytes=peak_memory(),
                  directed_four_cycle=dict(source_models=len(source), full_target_assignments=1 << (2 * order),
                                           direct_shape=shape(legacy), rectangle_shape=shape(updated),
                                           local_frontier=[4, 8, 2], clause_list=best),
                  sha256={name: hashlib.sha256((root / name).read_bytes()).hexdigest()
                          for name in ("rectangle_cover.py", "verify.py")})
    (root / "verification.json").write_text(json.dumps(output, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(output, indent=2))


if __name__ == "__main__":
    main()
