"""Portable canonical and boundary cases for list/precoloring and graph maps."""

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT.parent))
from np.graphs import Graph
from np.families.color_lists import ListColoring3 as Lists, Precoloring3 as Pre
from np.families.graph_maps import GraphMapping as Maps, KINDS
from np.testing.fixtures import encode_instance
from np.lab import oracle_models


def main():
    rows = []

    def add(problem, name, p, expected, roles=(), categories=()):
        actual = len(list(oracle_models(p)))
        if actual != expected:
            raise AssertionError((problem, name, expected, actual))
        rows.append(
            dict(
                id=problem + "/" + name,
                problem=problem,
                instance=encode_instance(p),
                expected_count=expected,
                roles=list(roles),
                categories=list(categories),
                provenance=dict(
                    kind="project-derived",
                    description="Explicit hand-counted graph instance, checked by independent full color/map enumeration. No external exercise text copied.",
                ),
            )
        )

    path = Graph(3, ((0, 1), (1, 2)), False)
    problem = "list-3-coloring"
    add(
        problem,
        "nontrivial",
        Lists(path, ((0, 1), (0, 1, 2), (1, 2))),
        5,
        ("nontrivial",),
    )
    add(
        problem,
        "positive-minimal",
        Lists(Graph(0, (), False), ()),
        1,
        ("positive-minimal",),
    )
    add(
        problem,
        "negative-minimal",
        Lists(Graph(1, (), False), ((),)),
        0,
        ("negative-minimal",),
        ("empty-list",),
    )
    add(
        problem,
        "all-colors",
        Lists(Graph(1, (), False), ((0, 1, 2),)),
        3,
        categories=("free-vertex",),
    )
    add(
        problem,
        "singleton",
        Lists(Graph(1, (), False), ((2,),)),
        1,
        categories=("fixed-label",),
    )
    add(
        problem,
        "singleton-reference-reused",
        Lists(Graph(2, ((0, 1),), False), ((0,), (1, 2))),
        2,
        categories=("reused-reference",),
    )
    add(
        problem,
        "conflicting-singletons",
        Lists(Graph(2, ((0, 1),), False), ((1,), (1,))),
        0,
        categories=("conflicting-colors",),
    )
    problem = "precoloring-extension-3"
    add(problem, "nontrivial", Pre(path, ((0, 0),)), 4, ("nontrivial",))
    add(
        problem,
        "positive-minimal",
        Pre(Graph(0, (), False), ()),
        1,
        ("positive-minimal",),
    )
    add(
        problem,
        "negative-minimal",
        Pre(Graph(2, ((0, 1),), False), ((0, 0), (1, 0))),
        0,
        ("negative-minimal",),
        ("inconsistent-partial-assignment",),
    )
    add(problem, "no-fixed-vertices", Pre(path, ()), 12, categories=("free-palette",))
    add(
        problem,
        "unused-fixed-color",
        Pre(Graph(1, (), False), ((0, 2),)),
        1,
        categories=("fixed-label",),
    )
    add(
        problem,
        "all-fixed-proper",
        Pre(path, ((0, 0), (1, 1), (2, 0))),
        1,
        categories=("all-fixed",),
    )
    add(
        problem,
        "four-clique-uncolorable",
        Pre(Graph(4, ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)), False), ()),
        0,
        categories=("canonical-unsat",),
    )
    cycle6 = Graph(6, tuple((v, (v + 1) % 6) for v in range(6)), False)
    add(
        "list-3-coloring",
        "six-cycle",
        Lists(cycle6, ((0, 1, 2),) * 6),
        66,
        categories=("canonical-cycle", "challenge"),
    )
    cycle5 = Graph(5, tuple((v, (v + 1) % 5) for v in range(5)), False)
    add(
        "list-3-coloring",
        "odd-cycle-two-colors",
        Lists(cycle5, ((0, 1),) * 5),
        0,
        categories=("odd-cycle", "challenge"),
    )
    add(
        "precoloring-extension-3",
        "six-cycle",
        Pre(cycle6, ()),
        66,
        categories=("canonical-cycle", "challenge"),
    )
    for kind in KINDS:
        add(
            kind,
            "six-cycle-self-map",
            Maps(cycle6, cycle6, kind),
            132 if kind == "graph-homomorphism" else 12,
            categories=("canonical-cycle", "challenge", "raw-multiplicity"),
        )
        add(
            kind,
            "nontrivial",
            Maps(
                Graph(2, ((0, 1),), False),
                Graph(3, ((0, 1), (0, 2), (1, 2)), False),
                kind,
            ),
            6,
            ("nontrivial",),
        )
        add(
            kind,
            "positive-minimal",
            Maps(Graph(0, (), True), Graph(0, (), True), kind),
            1,
            ("positive-minimal",),
            ("empty-map",),
        )
        add(
            kind,
            "negative-minimal",
            Maps(Graph(1, (), True), Graph(0, (), True), kind),
            0,
            ("negative-minimal",),
            ("empty-host",),
        )
        add(
            kind,
            "empty-pattern-nonempty-host",
            Maps(Graph(0, (), False), Graph(3, ((0, 1),), False), kind),
            1,
            categories=("empty-pattern",),
        )
        add(
            kind,
            "independent-pattern-extra-edge",
            Maps(Graph(2, (), False), Graph(2, ((0, 1),), False), kind),
            4
            if kind == "graph-homomorphism"
            else 0
            if kind == "induced-subgraph-isomorphism"
            else 2,
            categories=("induced-nonedge",),
        )
        add(
            kind,
            "directed-reversed-labels",
            Maps(Graph(2, ((0, 1),)), Graph(2, ((1, 0),)), kind),
            1,
            categories=("arc-orientation",),
        )
        cycle = Graph(3, ((0, 1), (1, 2), (2, 0)))
        add(
            kind,
            "directed-cycle-rotations",
            Maps(cycle, cycle, kind),
            3,
            categories=("labeled-embeddings",),
        )
        add(
            kind,
            "hall-star-versus-path",
            Maps(
                Graph(4, ((0, 1), (1, 2), (2, 3)), False),
                Graph(4, ((0, 1), (0, 2), (0, 3)), False),
                kind,
            ),
            18 if kind == "graph-homomorphism" else 0,
            categories=("injectivity", "hall-support"),
        )
    (ROOT / "fixtures/graph_maps.json").write_text(
        json.dumps(
            dict(schema_version=1, family="graph-maps-and-lists", cases=rows), indent=2
        )
        + "\n",
        encoding="utf-8",
    )
    invalid_path = ROOT / "invalid_fixtures.json"
    data = json.loads(invalid_path.read_text(encoding="utf-8"))
    known = {r["id"] for r in data["cases"]}

    def bad(problem, name, p, field, value):
        identifier = problem + "/invalid/" + name
        if identifier in known:
            return
        encoded = encode_instance(p)
        encoded["fields"][field] = value
        data["cases"].append(
            dict(
                id=identifier,
                problem=problem,
                instance=encoded,
                expected_error="ValueError",
                categories=["invalid-input", name],
            )
        )

    bad(
        "list-3-coloring",
        "color-outside-palette",
        Lists(Graph(1, (), False), ((0,),)),
        "lists",
        [[3]],
    )
    bad(
        "list-3-coloring",
        "wrong-list-count",
        Lists(Graph(1, (), False), ((0,),)),
        "lists",
        [],
    )
    bad(
        "precoloring-extension-3",
        "duplicate-fixed-vertex",
        Pre(Graph(1, (), False), ()),
        "fixed",
        [[0, 0], [0, 1]],
    )
    bad(
        "precoloring-extension-3",
        "invalid-fixed-color",
        Pre(Graph(1, (), False), ()),
        "fixed",
        [[0, 3]],
    )
    for kind in KINDS:
        encoded = encode_instance(Maps(Graph(1, ()), Graph(1, ()), kind))
        host = encode_instance(Graph(1, (), False))
        identifier = kind + "/invalid/direction-mismatch"
        if identifier not in known:
            encoded["fields"]["host"] = host
            data["cases"].append(
                dict(
                    id=identifier,
                    problem=kind,
                    instance=encoded,
                    expected_error="ValueError",
                    categories=["invalid-input", "direction-mismatch"],
                )
            )
    invalid_path.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    print("Wrote", len(rows), "counted graph/list cases")


if __name__ == "__main__":
    main()
