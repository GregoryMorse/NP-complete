"""Measure exact affine finishes and individualization on known graph pairs."""

import argparse
from dataclasses import asdict
from itertools import combinations
from math import factorial
import json
from time import perf_counter

from np.families.graph_maps import GraphMapping
from np.graph_isomorphism import solve_isomorphism
from np.graphs import Graph
from np.testing.graph_isomorphism import (
    colored_cfi, four_vertex_flip_graph, matching_group_coupling, matching_group_lift,
    prism, regular_cores_with_switches, translation_ring,
)


def _measure(left, right, expected, *, colors=None, limit=4, separating_rows=True,
             orbit_pruning=False, matching_propagation=False):
    start = perf_counter()
    result = solve_isomorphism(left, right, left_colors=colors, right_colors=colors,
                               count=True, affine_cell_limit=limit, separating_rows=separating_rows,
                               orbit_pruning=orbit_pruning, matching_propagation=matching_propagation)
    elapsed = perf_counter() - start
    if result.solution_count != expected:
        raise RuntimeError("count disagrees with the fixture")
    witness = result.mapping
    if (witness is None) != (expected == 0):
        raise RuntimeError("witness existence disagrees with the count")
    if witness is not None:
        if not GraphMapping(left, right, "induced-subgraph-isomorphism").accepts(witness):
            raise RuntimeError("invalid isomorphism")
        if colors is not None and any(colors[u] != colors[v] for u, v in enumerate(witness)):
            raise RuntimeError("isomorphism changed a color")
    report = asdict(result)
    report.pop("mapping")
    return dict(report, seconds=round(elapsed, 6))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prism", type=int, nargs="+")
    parser.add_argument("--translation-bits", type=int, nargs="+",
                        help="add uncolored translation rings with these coordinate widths")
    parser.add_argument("--compare-bounded", action="store_true",
                        help="also run with affine finishes restricted to cells of size at most four")
    parser.add_argument("--compare-refinement", action="store_true",
                        help="also run exact counting by refinement and individualization")
    parser.add_argument("--switches", type=int, nargs="+", help="compare certified swaps on the branching obstruction")
    parser.add_argument("--arm-length", type=int, default=0, help="add this many pairs to each switch")
    parser.add_argument("--matching-lift", action="append", nargs=2, type=int, metavar=("DIMENSION", "COPIES"),
                        help="count uncolored S3 matching lifts of the specified size")
    parser.add_argument("--matching-path", type=int, nargs="+", metavar="COMPONENTS",
                        help="couple uncolored S3 lifts along a path of the chosen size")
    args = parser.parse_args()
    for size in args.matching_path or ():
        if size < 2:
            parser.error("matching path needs at least two components")
        quotient = Graph(size, tuple((i, i + 1) for i in range(size - 1)), False)
        left = matching_group_coupling(quotient)
        right = matching_group_coupling(quotient, changed_edge=quotient.edges[0])
        for target, count in ((left, 4 * 3**size), (right, 0)):
            row = dict(path=size, vertices=left.nvertices,
                       matching=_measure(left, target, count, matching_propagation=True))
            if args.compare_refinement:
                row["refinement"] = _measure(left, target, count, limit=0)
            print(json.dumps(row), flush=True)
    for dimension, copies in args.matching_lift or ():
        if min(dimension, copies) < 1:
            parser.error("matching lift dimension and copy count must be positive")
        left = matching_group_lift(dimension, copies=copies)
        right = matching_group_lift(dimension, copies=copies, change_order=True)
        for target, count in ((left, factorial(copies) * (6 ** dimension) ** copies), (right, 0)):
            row = dict(dimension=dimension, copies=copies, vertices=left.nvertices,
                       matching=_measure(left, target, count, matching_propagation=True))
            if args.compare_refinement:
                row["refinement"] = _measure(left, target, count, limit=0)
            print(json.dumps(row), flush=True)
    if args.arm_length < 0 or any(switches < 1 for switches in args.switches or ()):
        parser.error("switch counts must be positive and arm length must be nonnegative")
    for switches in args.switches or ():
        left, right, _ = regular_cores_with_switches(switches, arm_length=args.arm_length)
        row = dict(switches=switches, arm_length=args.arm_length, vertices=left.nvertices,
                   baseline=_measure(left, right, 0), orbit_pruning=_measure(left, right, 0, orbit_pruning=True))
        print(json.dumps(row), flush=True)
    if (args.switches or args.matching_lift or args.matching_path) and not (args.prism or args.translation_bits):
        return
    prisms = args.prism if args.prism is not None else (() if args.translation_bits else (4, 6, 8))
    if any(size < 3 for size in (*prisms, *(args.translation_bits or ()))):
        parser.error("prism size and translation width must be at least three")

    graph = four_vertex_flip_graph()
    base = Graph(4, tuple(combinations(range(4), 2)), directed=False)
    uncolored, _ = colored_cfi(base)
    uncolored_twisted, _ = colored_cfi(base, twisted_edge=base.edges[0])
    cases = [("uncolored flip cells", graph, graph, 4, None),
             ("uncolored CFI K4", uncolored, uncolored, 192, None),
             ("uncolored CFI K4, twisted", uncolored, uncolored_twisted, 0, None)]
    for bits in args.translation_bits or ():
        left = translation_ring(bits)
        right = translation_ring(bits, twisted=True)
        cases.extend(((f"translation ring {bits}", left, left, 1 << bits, None),
                      (f"translation ring {bits}, twisted", left, right, 0, None)))
    for size in prisms:
        base = prism(size)
        left, colors = colored_cfi(base)
        right, _ = colored_cfi(base, twisted_edge=base.edges[0])
        cases.extend(((f"CFI prism {size}", left, left, 1 << (size + 1), colors),
                      (f"CFI prism {size}, twisted", left, right, 0, colors)))
    for name, left, right, expected, colors in cases:
        row = dict(case=name, vertices=left.nvertices, affine=_measure(left, right, expected, colors=colors))
        if args.compare_bounded:
            row["bounded"] = _measure(left, right, expected, colors=colors, separating_rows=False)
        if args.compare_refinement:
            row["refinement"] = _measure(left, right, expected, colors=colors, limit=0)
        print(json.dumps(row), flush=True)


if __name__ == "__main__":
    main()

