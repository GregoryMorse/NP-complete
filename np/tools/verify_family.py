"""Run a named family's independent tests and save hashed evidence."""

import hashlib
import io
import json
import sys
import time
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT.parent))
FAMILIES = {
    "partitions": dict(
        test=["np.tests.test_partitions", "np.tests.test_coloring_count"],
        sources=[
            "families/partitions.py",
            "families/coloring.py",
            "transforms/partitions.py",
            "transforms/coloring.py",
            "encodings/partition_cnf.py",
            "encodings/value_precedence.py",
            "encodings/normalization.py",
            "encodings/partition_sizes.py",
            "encodings/recipe_sizes.py",
            "encodings/functional.py",
            "encodings/binary_domains.py",
            "classic.py",
            "graphs.py",
            "circuits.py",
            "model.py",
            "reductions.py",
            "formulas.py",
            "lab.py",
            "families/dispatch.py",
            "tests/test_partitions.py",
            "tests/test_coloring_count.py",
        ],
    ),
    "walks": dict(
        test="np.tests.test_walks",
        sources=[
            "families/walks.py",
            "families/partitions.py",
            "transforms/walks.py",
            "encodings/walk_cnf.py",
            "encodings/walk_sizes.py",
            "encodings/recipe_sizes.py",
            "encodings/functional.py",
            "encodings/binary_domains.py",
            "classic.py",
            "rubin.py",
            "graphs.py",
            "circuits.py",
            "model.py",
            "reductions.py",
            "formulas.py",
            "lab.py",
            "families/dispatch.py",
            "tests/test_walks.py",
            "tests/test_partitions.py",
        ],
    ),
    "deletions": dict(
        test=["np.tests.test_deletion_native", "np.tests.test_deletion_encodings"],
        sources=[
            "families/deletions.py",
            "families/obstructions.py",
            "families/deletion_views.py",
            "families/cover_tables.py",
            "families/deletion_search.py",
            "transforms/deletions.py",
            "encodings/deletion_cnf.py",
            "encodings/deletion_layout.py",
            "encodings/deletion_sizes.py",
            "encodings/logic.py",
            "encodings/cardinality.py",
            "encodings/local_tuples.py",
            "encodings/functional.py",
            "encodings/binary_domains.py",
            "classic.py",
            "circuits.py",
            "graphs.py",
            "model.py",
            "reductions.py",
            "formulas.py",
            "lab.py",
            "families/dispatch.py",
            "tests/test_deletion_native.py",
            "tests/test_deletion_encodings.py",
        ],
    ),
    "sets_matching": dict(
        test="np.tests.test_set_matching",
        sources=[
            "families/set_matching.py",
            "transforms/set_matching.py",
            "encodings/set_matching_sizes.py",
            "families/boolean.py",
            "transforms/boolean.py",
            "encodings/boolean_sizes.py",
            "families/boolean_gadgets.py",
            "families/table_engine.py",
            "families/common.py",
            "classic.py",
            "circuits.py",
            "graphs.py",
            "model.py",
            "reductions.py",
            "formulas.py",
            "lab.py",
            "families/dispatch.py",
            "tests/test_set_matching.py",
        ],
    ),
    "graph_maps": dict(
        test=[
            "np.tests.test_graph_map_family",
            "np.tests.test_graph_map_encodings",
            "np.tests.test_graph_map_transfers",
        ],
        sources=[
            "families/color_lists.py",
            "families/all_different.py",
            "families/graph_maps.py",
            "families/clique_counts.py",
            "families/cycle_maps.py",
            "transforms/graph_maps.py",
            "encodings/graph_anchors.py",
            "transforms/coloring.py",
            "families/coloring.py",
            "encodings/graph_map_sizes.py",
            "encodings/graph_map_cnf.py",
            "encodings/binary_domains.py",
            "encodings/exact_one.py",
            "encodings/constraint_sizes.py",
            "encodings/size_maps.py",
            "encodings/functional.py",
            "families/csp.py",
            "families/common.py",
            "classic.py",
            "circuits.py",
            "graphs.py",
            "rubin.py",
            "model.py",
            "reductions.py",
            "formulas.py",
            "lab.py",
            "families/dispatch.py",
            "registry.py",
            "routing.py",
            "counting_contracts.py",
            "tests/test_graph_map_family.py",
            "tests/test_graph_map_encodings.py",
            "tests/test_graph_map_transfers.py",
        ],
    ),
    "constraints": dict(
        test="np.tests.test_constraint_family",
        sources=[
            "families/linear.py",
            "families/quadratic.py",
            "families/csp.py",
            "families/table_engine.py",
            "transforms/constraints.py",
            "encodings/constraint_sizes.py",
            "encodings/functional.py",
            "classic.py",
            "circuits.py",
            "model.py",
            "reductions.py",
            "formulas.py",
            "lab.py",
            "families/dispatch.py",
            "tests/test_constraint_family.py",
        ],
    ),
    "boolean": dict(
        test="np.tests.test_boolean_family",
        sources=[
            "families/boolean.py",
            "families/boolean_gadgets.py",
            "families/table_engine.py",
            "transforms/boolean.py",
            "encodings/boolean_sizes.py",
            "encodings/functional.py",
            "families/common.py",
            "classic.py",
            "circuits.py",
            "model.py",
            "reductions.py",
            "formulas.py",
            "lab.py",
            "families/dispatch.py",
            "tests/test_boolean_family.py",
        ],
    ),
}


def run_family(family, *, suite=None, stream=None):
    """Run a family's cases once and write evidence from that actual result."""
    spec = FAMILIES[family]
    stream = io.StringIO() if stream is None else stream
    offset = stream.tell()
    start = time.perf_counter()
    if suite is None:
        suite = (unittest.defaultTestLoader.loadTestsFromNames(spec["test"])
                 if isinstance(spec["test"], list)
                 else unittest.defaultTestLoader.loadTestsFromName(spec["test"]))
    result = unittest.TextTestRunner(stream=stream, verbosity=2).run(suite)
    shared = (
        "encodings/subset_sum.py",
        "encodings/logic.py",
        "families/coloring.py",
        "families/partitions.py",
        "encodings/recipe_sizes.py",
        "transforms/__init__.py",
        "verify.py",
        "counting_contracts.py",
        "families/independent_sets.py",
        "families/exact_cover.py",
        "encodings/exact_one.py",
        "encodings/set_cnf.py",
        "encodings/local_tuples.py",
        "classic_sizes.py",
        "encodings/subset_policy.py",
        "encodings/ilp_polarity.py",
        "encodings/subset_masks.py",
        "graph_certificates.py",
        "transforms/subset_ilp.py",
        "encodings/weighted_rows.py",
        "encodings/full_adder.py",
        "encodings/cell_inputs.py",
        "encodings/half_adder.py",
        "transforms/ilp_cnf.py",
    )
    source_files = [ROOT / p for p in (*spec["sources"], *shared)] + [
        Path(__file__).resolve()
    ]
    report = dict(
        family=family,
        successful=result.wasSuccessful(),
        tests_run=result.testsRun,
        failures=len(result.failures),
        errors=len(result.errors),
        elapsed_seconds=time.perf_counter() - start,
        sha256={
            str(p.relative_to(ROOT)).replace("\\", "/"): hashlib.sha256(
                p.read_bytes()
            ).hexdigest()
            for p in source_files
        },
        test_log=stream.getvalue()[offset:],
    )
    (ROOT / "results" / ("family_" + family + ".json")).write_text(
        json.dumps(report, indent=2) + "\n", encoding="utf-8"
    )
    return result


def main():
    stream = io.StringIO()
    result = run_family(sys.argv[1], stream=stream)
    print(stream.getvalue(), end="")
    raise SystemExit(0 if result.wasSuccessful() else 1)


if __name__ == "__main__":
    main()
