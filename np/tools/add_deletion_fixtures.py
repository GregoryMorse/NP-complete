"""Portable full-deletion witnesses, boundary cases, and malformed schemas."""

from itertools import combinations
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT.parent))
from np.graphs import Graph
from np.families.deletions import GraphDeletion, KINDS
from np.testing.fixtures import encode_instance
from np.lab import oracle_models


def main():
    rows = []

    def add(kind, name, graph, k, expected, roles=(), categories=()):
        p = GraphDeletion(graph, k, kind)
        actual = len(tuple(oracle_models(p)))
        if actual != expected:
            raise AssertionError((kind, name, expected, actual))
        rows.append(
            dict(
                id=kind + "/" + name,
                problem=kind,
                instance=encode_instance(p),
                expected_count=expected,
                roles=list(roles),
                categories=list(categories),
                provenance=dict(
                    kind="project-derived",
                    description="Hand-derived graph/count checked by independent eligible-subset enumeration and DSU/Kahn verification; no external exercise prose copied.",
                ),
            )
        )

    triangle = Graph(3, tuple(combinations(range(3), 2)), False)
    directed_triangle = Graph(3, ((0, 1), (1, 2), (2, 0)), True)
    c4 = Graph(4, tuple((v, (v + 1) % 4) for v in range(4)), False)
    c5 = Graph(5, tuple((v, (v + 1) % 5) for v in range(5)), False)
    k4 = Graph(4, tuple(combinations(range(4), 2)), False)
    fan = Graph(5, ((0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (0, 4), (1, 4)), False)
    for kind in KINDS:
        directed = kind.startswith("directed-")
        add(
            kind,
            "nontrivial",
            directed_triangle if directed else triangle,
            1,
            3,
            ("nontrivial",),
            ("single-cycle",),
        )
        add(
            kind,
            "positive-minimal",
            Graph(0, (), directed),
            0,
            1,
            ("positive-minimal",),
            ("empty-instance",),
        )
        add(
            kind,
            "negative-minimal",
            Graph(0, (), directed),
            -1,
            0,
            ("negative-minimal",),
            ("negative-bound",),
        )
    kind = "feedback-vertex-set"
    add(
        kind,
        "triangle-two-deletions",
        triangle,
        2,
        6,
        categories=("nonminimal-deletions",),
    )
    add(kind, "triangle-unrestricted", triangle, 3, 7, categories=("full-budget",))
    add(kind, "four-cycle", c4, 1, 4, categories=("canonical-cycle",))
    add(
        kind,
        "four-clique",
        k4,
        2,
        6,
        categories=(
            "challenge",
            "tight-bound",
        ),
    )
    add(
        kind,
        "forest-free-choices",
        Graph(3, ((0, 1), (1, 2)), False),
        1,
        4,
        categories=(
            "acyclic",
            "free-choices",
        ),
    )
    add(
        kind,
        "two-triangles-and-isolate",
        Graph(7, ((0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5)), False),
        2,
        9,
        categories=(
            "components",
            "isolated-vertex",
        ),
    )
    add(
        kind,
        "fan-slack-fibers",
        fan,
        2,
        9,
        categories=(
            "challenge",
            "nonuniform-reference-fibers",
        ),
    )
    add(
        kind,
        "wide-free-bound",
        Graph(4, (), False),
        1 << 127,
        16,
        categories=(
            "128-bit-bound",
            "isolated-vertices",
        ),
    )
    kind = "directed-feedback-vertex-set"
    add(
        kind,
        "two-cycle-and-isolate",
        Graph(3, ((0, 1), (1, 0)), True),
        1,
        2,
        categories=(
            "two-cycle",
            "isolated-vertex",
        ),
    )
    add(
        kind,
        "four-cycle-two-deletions",
        Graph(4, ((0, 1), (1, 2), (2, 3), (3, 0)), True),
        2,
        10,
        categories=(
            "canonical-cycle",
            "nonminimal-deletions",
        ),
    )
    add(
        kind,
        "dag-free-vertices",
        Graph(4, ((0, 1), (1, 2)), True),
        1,
        5,
        categories=(
            "acyclic",
            "vertex-slots",
        ),
    )
    complete = Graph(
        3, tuple((a, b) for a in range(3) for b in range(3) if a != b), True
    )
    add(
        kind,
        "bidirected-clique",
        complete,
        2,
        3,
        categories=(
            "bidirected",
            "challenge",
        ),
    )
    add(
        kind,
        "bidirected-full-budget",
        complete,
        3,
        4,
        categories=(
            "bidirected",
            "full-budget",
        ),
    )
    add(
        kind,
        "two-cyclic-sccs-and-isolate",
        Graph(5, ((0, 1), (1, 0), (2, 3), (3, 2)), True),
        3,
        12,
        categories=(
            "sccs",
            "free-choices",
        ),
    )
    kind = "directed-feedback-arc-set"
    add(
        kind,
        "two-cycle",
        Graph(2, ((0, 1), (1, 0)), True),
        1,
        2,
        categories=("two-cycle",),
    )
    add(
        kind,
        "triangle-two-deletions",
        directed_triangle,
        2,
        6,
        categories=("nonminimal-deletions",),
    )
    add(
        kind,
        "dag-free-arcs",
        Graph(4, ((0, 1), (1, 2)), True),
        1,
        3,
        categories=(
            "acyclic",
            "arc-slots",
        ),
    )
    add(
        kind,
        "two-sccs-and-free-arc",
        Graph(4, ((0, 1), (1, 0), (2, 3), (3, 2), (1, 2)), True),
        3,
        12,
        categories=(
            "sccs",
            "free-arc",
        ),
    )
    arcs = [(0, 1), (2, 3)]
    arcs.extend(arc for v in (4, 5, 6) for arc in ((1, v), (v, 2)))
    arcs.extend(arc for v in (7, 8, 9) for arc in ((3, v), (v, 0)))
    add(
        kind,
        "port-slack-fibers",
        Graph(10, tuple(arcs), True),
        2,
        27,
        categories=(
            "challenge",
            "nonuniform-reference-fibers",
        ),
    )
    add(
        kind,
        "complete-three-tight",
        complete,
        3,
        6,
        categories=(
            "canonical-complete",
            "challenge",
        ),
    )
    add(
        kind,
        "complete-three-full-budget",
        complete,
        6,
        25,
        categories=(
            "canonical-complete",
            "full-budget",
        ),
    )
    kind = "odd-cycle-transversal"
    add(
        kind,
        "even-cycle-no-deletion",
        c4,
        0,
        1,
        categories=(
            "bipartite",
            "even-cycle",
        ),
    )
    add(
        kind,
        "even-cycle-free-deletions",
        c4,
        1,
        5,
        categories=(
            "bipartite",
            "free-choices",
        ),
    )
    add(
        kind,
        "five-cycle",
        c5,
        1,
        5,
        categories=(
            "odd-cycle",
            "challenge",
        ),
    )
    add(kind, "four-clique-impossible", k4, 1, 0, categories=("impossible-bound",))
    add(
        kind,
        "four-clique-two-deletions",
        k4,
        2,
        6,
        categories=(
            "challenge",
            "tight-bound",
        ),
    )
    add(
        kind,
        "triangle-two-deletions",
        triangle,
        2,
        6,
        categories=("nonminimal-deletions",),
    )
    add(
        kind, "fan-slack-fibers", fan, 2, 9, categories=("nonuniform-reference-fibers",)
    )
    add(
        kind,
        "bipartite-free-choices",
        Graph(3, ((0, 1), (1, 2)), False),
        2,
        7,
        categories=(
            "bipartite",
            "free-choices",
        ),
    )
    (ROOT / "fixtures/deletions.json").write_text(
        json.dumps(
            dict(schema_version=1, family="graph-deletion", cases=rows), indent=2
        )
        + "\n",
        encoding="utf-8",
    )
    path = ROOT / "invalid_fixtures.json"
    invalid = json.loads(path.read_text(encoding="utf-8"))
    known = {r["id"] for r in invalid["cases"]}

    def bad(kind, name, field, value):
        identifier = kind + "/invalid/" + name
        if identifier in known:
            return
        p = GraphDeletion(Graph(1, (), kind.startswith("directed-")), 0, kind)
        encoded = encode_instance(p)
        encoded["fields"][field] = value
        invalid["cases"].append(
            dict(
                id=identifier,
                problem=kind,
                instance=encoded,
                expected_error="ValueError",
                categories=["invalid-input", name],
            )
        )

    for kind in KINDS:
        bad(
            kind,
            "wrong-direction",
            "graph",
            encode_instance(Graph(1, (), not kind.startswith("directed-"))),
        )
        bad(kind, "boolean-bound", "threshold", True)
        graph = encode_instance(Graph(1, (), kind.startswith("directed-")))
        graph["fields"]["edges"] = [[0, 0]]
        bad(kind, "self-loop", "graph", graph)
    bad(KINDS[0], "unknown-kind", "kind", "unsupported")
    bad(KINDS[0], "missing-graph", "graph", None)
    path.write_text(json.dumps(invalid, indent=2) + "\n", encoding="utf-8")
    print("Wrote", len(rows), "counted deletion cases")


if __name__ == "__main__":
    main()
