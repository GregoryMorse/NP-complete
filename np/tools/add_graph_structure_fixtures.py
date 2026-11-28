"""Portable canonical block and variable-length path/cycle boundaries."""

import json
import sys
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT.parent))
from np.graphs import Graph
from np.families.partitions import CliquePartition
from np.families.walks import LongestWalk
from np.testing.fixtures import encode_instance
from np.lab import oracle_models


def main():
    rows = []

    def add(p, name, expected, roles=(), categories=()):
        actual = len(tuple(oracle_models(p)))
        if actual != expected:
            raise AssertionError((p, name, actual, expected))
        rows.append(
            dict(
                id=p.kind + "/" + name,
                problem=p.kind,
                instance=encode_instance(p),
                expected_count=expected,
                roles=list(roles),
                categories=list(categories),
                provenance=dict(
                    kind="project-derived",
                    description="Hand-derived canonical partition/path/cycle counts checked against independent restricted-label or permutation oracles. No external exercise prose copied.",
                ),
            )
        )

    empty = Graph(0, (), False)
    k3 = Graph(3, tuple(combinations(range(3), 2)), False)
    k4 = Graph(4, tuple(combinations(range(4), 2)), False)
    c4 = Graph(4, ((0, 1), (1, 2), (2, 3), (0, 3)), False)
    c5 = Graph(5, ((0, 1), (1, 2), (2, 3), (3, 4), (0, 4)), False)
    p3 = Graph(3, ((0, 1), (1, 2)), False)

    def cp(g, k, name, expected, roles=(), categories=()):
        add(CliquePartition(g, k), name, expected, roles, categories)

    cp(k3, 2, "nontrivial", 4, ("nontrivial",), ("multiple-block-counts",))
    cp(empty, 0, "positive-minimal", 1, ("positive-minimal",), ("empty-partition",))
    cp(empty, -1, "negative-minimal", 0, ("negative-minimal",), ("negative-bound",))
    for k, expected in ((0, 0), (1, 1), (3, 5), (4, 5)):
        cp(
            k3,
            k,
            "triangle-bound-" + str(k),
            expected,
            categories=("complete-graph", "bound"),
        )
    cp(k4, 2, "four-clique-two-blocks", 8, categories=("stirling",))
    cp(k4, 3, "four-clique-three-blocks", 14, categories=("stirling",))
    cp(k4, 4, "four-clique-all-blocks", 15, categories=("bell",))
    cp(
        Graph(3, (), False),
        2,
        "too-few-singletons",
        0,
        categories=("edgeless", "impossible-bound"),
    )
    cp(
        Graph(3, (), False),
        3,
        "forced-singletons",
        1,
        categories=("edgeless", "unique"),
    )
    cp(
        Graph(3, (), False),
        1 << 127,
        "huge-bound-same-partition",
        1,
        categories=("integer-width", "no-padding-multiplicity"),
    )
    cp(k3, -(1 << 127), "huge-negative-bound", 0, categories=("integer-width",))
    cp(p3, 2, "three-path-two-blocks", 2, categories=("path",))
    cp(p3, 3, "three-path-all-blocks", 3, categories=("path",))
    for g, name, values in (
        (c4, "four-cycle", ((2, 2), (3, 6), (4, 7))),
        (c5, "five-cycle", ((2, 0), (3, 5), (4, 10), (5, 11))),
    ):
        for k, expected in values:
            cp(
                g,
                k,
                name + "-" + str(k),
                expected,
                categories=("cycle", "matching-blocks"),
            )
    pairs = Graph(4, ((0, 1), (2, 3)), False)
    for k, expected in ((2, 1), (3, 3), (4, 4)):
        cp(
            pairs,
            k,
            "two-components-" + str(k),
            expected,
            categories=("component-product",),
        )
    for kind, g, k, expected in (
        ("longest-path", p3, 2, 3),
        ("longest-cycle", k4, 3, 7),
    ):
        add(
            LongestWalk(g, k, kind),
            "nontrivial",
            expected,
            ("nontrivial",),
            ("multiple-lengths",),
        )
        add(
            LongestWalk(
                Graph(1, (), False) if kind == "longest-path" else k3,
                1 if kind == "longest-path" else 3,
                kind,
            ),
            "positive-minimal",
            1,
            ("positive-minimal",),
            ("minimum-valid-order",),
        )
        add(
            LongestWalk(empty, 0, kind),
            "negative-minimal",
            0,
            ("negative-minimal",),
            ("empty-no-witness",),
        )
        add(
            LongestWalk(g, -(1 << 127), kind),
            "huge-negative-threshold",
            6 if kind == "longest-path" else 7,
            categories=("signed-bound", "minimum-structural-length"),
        )
        add(
            LongestWalk(g, 1 << 127, kind),
            "huge-impossible-threshold",
            0,
            categories=("integer-width", "impossible-bound"),
        )
    for g, name, kind, values in (
        (p3, "line-three", "longest-path", ((0, 6), (1, 6), (3, 1), (4, 0))),
        (k4, "four-clique", "longest-path", ((1, 34), (2, 30), (3, 24), (4, 12))),
        (c4, "four-cycle", "longest-path", ((1, 16), (3, 8), (4, 4))),
        (c4, "four-cycle", "longest-cycle", ((0, 1), (3, 1), (4, 1), (5, 0))),
        (c5, "five-cycle", "longest-cycle", ((3, 1), (5, 1), (6, 0))),
        (k4, "four-clique", "longest-cycle", ((4, 3), (5, 0))),
    ):
        for k, expected in values:
            add(
                LongestWalk(g, k, kind),
                name + "-" + str(k),
                expected,
                categories=("canonical", "boundary"),
            )
    from np.model import CNF

    for source in ("sat", "3sat"):
        rows.append(
            dict(
                id=source + "/free-three-for-partitions",
                problem=source,
                instance=encode_instance(CNF(3, ())),
                expected_count=8,
                roles=[],
                categories=["free-variables", "matching-partitions"],
                provenance=dict(
                    kind="project-derived",
                    description="Three independent Boolean choices; all eight full assignments.",
                ),
            )
        )
    (ROOT / "fixtures/graph_structure.json").write_text(
        json.dumps(
            dict(
                schema_version=1, family="clique-partitions-and-long-walks", cases=rows
            ),
            indent=2,
        )
        + "\n",
        encoding="utf8",
    )
    path = ROOT / "invalid_fixtures.json"
    invalid = json.loads(path.read_text(encoding="utf8"))
    known = {r["id"] for r in invalid["cases"]}
    for p in (
        CliquePartition(empty, 0),
        LongestWalk(empty, 0),
        LongestWalk(empty, 0, "longest-cycle"),
    ):
        changes = [
            ("wrong-direction", "graph", encode_instance(Graph(1, (), True))),
            ("boolean-bound", "threshold", True),
            ("missing-graph", "graph", None),
        ]
        graph = encode_instance(Graph(1, (), False))
        graph["fields"]["edges"] = [[0, 0]]
        changes.append(("self-loop", "graph", graph))
        if isinstance(p, LongestWalk):
            changes.append(("unknown-kind", "kind", "wrong"))
        for name, field, value in changes:
            identifier = p.kind + "/invalid/" + name
            if identifier in known:
                continue
            encoded = encode_instance(p)
            encoded["fields"][field] = value
            invalid["cases"].append(
                dict(
                    id=identifier,
                    problem=p.kind,
                    instance=encoded,
                    expected_error="ValueError",
                    categories=["invalid-input", name],
                )
            )
    path.write_text(json.dumps(invalid, indent=2) + "\n", encoding="utf8")
    print("Wrote", len(rows), "counted graph-structure fixtures")


if __name__ == "__main__":
    main()
