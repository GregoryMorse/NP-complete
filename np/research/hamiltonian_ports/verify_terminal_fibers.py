"""Exhaustive counted check of all eight signed ternary clauses in the two cycle domains.

Run with python -Bm np.research.hamiltonian_ports.verify_terminal_fibers.
The expected optional multiplicity counts true occurrences in each clause.
This finite test uses the native graph solver even for the 1,359-vertex graph.
"""

from collections import Counter
from itertools import product
from math import prod

from np.graphs import cycles
from np.model import CNF
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor, decode_with_tag, encode_with_tag, recover_count
from .terminal import DHC, UHC, build


def census(endpoint):
    rows = tuple(product((1, -1), (2, -2), (3, -3)))
    worlds = tuple(product((False, True), repeat=3))
    stats = Counter()
    for mask in range(256):
        formula = CNF(3, tuple(row for i, row in enumerate(rows) if mask & (1 << i)))
        solutions = [w for w in worlds if formula.accepts(w)]
        assert len(solutions) == 8 - mask.bit_count()
        # Each signed ternary clause excludes one word. All rows here are
        # distinct and the same width, so normalization preserves the product.
        multiplicities = {
            w: prod(sum(w[abs(lit)-1] == (lit > 0) for lit in row) for row in formula.clauses)
            for w in solutions
        }
        for mode in ('decision', 'exact', 'strict_division'):
            route = build(formula, endpoint, contract=mode)
            graph = route.target
            targets = set(cycles(graph))
            stats['inventories'] += 1
            stats['largest_order'] = max(stats['largest_order'], graph.nvertices)
            stats[mode] += len(targets)
            if mode == 'decision':
                fibers = Counter(route.decode(y) for y in targets)
                assert fibers == multiplicities, (endpoint, mask, fibers, multiplicities)
                stats['unequal_fibers'] += len(set(fibers.values())) > 1
                stats['excess_profiles'] += len(targets) > len(solutions)
            else:
                factor = 2 if mode == 'strict_division' else 1
                assert count_factor(route) == factor
                assert recover_count(route, len(targets)) == len(solutions)
                images = {encode_with_tag(route, w, t): (w, t) for w in solutions for t in range(factor)}
                assert images.keys() == targets, (endpoint, mask, mode)
                assert all(decode_with_tag(route, y) == images[y] for y in targets)
    # Summing over all subsets, each assignment contributes 128 exact
    # witnesses. Optional detours contribute product(1 + true occurrences).
    assert stats['exact'] == 8 * 128 and stats['strict_division'] == 16 * 128
    assert stats['decision'] == 8 * (2**3) * (3**3) * 4
    assert stats['unequal_fibers'] and stats['excess_profiles']
    return dict(stats)


if __name__ == '__main__':
    limit_memory(250)
    for kind in (DHC, UHC):
        print(kind, census(kind), flush=True)
    print('Peak bytes', peak_memory())
