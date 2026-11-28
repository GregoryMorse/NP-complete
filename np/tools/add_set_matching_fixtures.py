"""Small counted set/matching cases and explicit malformed encodings."""

from itertools import combinations, product
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT.parent))
from np.families.set_matching import (
    SetPacking as Packing,
    ExactThreeCover as X3C,
    ThreeMatching as Matching,
    PerfectThreeMatching as Perfect,
)
from np.testing.fixtures import encode_instance
from np.lab import oracle_models


def main():
    rows = []

    def add(p, name, expected, roles=(), categories=()):
        actual = len(tuple(oracle_models(p)))
        if actual != expected:
            raise AssertionError((p.kind, name, expected, actual))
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
                    description="Hand-derived instance checked by independent complete eligible-subset or coordinate-injection enumeration; no external exercise text copied.",
                ),
            )
        )

    add(
        Packing(2, ((0,), (1,), (), (0,)), 2),
        "nontrivial",
        7,
        ("nontrivial",),
        ("indexed-duplicates", "empty-row"),
    )
    add(
        Packing(0, (), 0),
        "positive-minimal",
        1,
        ("positive-minimal",),
        ("empty-instance",),
    )
    add(
        Packing(0, (), 1),
        "negative-minimal",
        0,
        ("negative-minimal",),
        ("impossible-threshold",),
    )
    add(
        Packing(1, ((0,), (0,)), 1),
        "equal-indexed-rows",
        2,
        categories=("indexed-duplicates",),
    )
    add(
        Packing(0, ((),) * 3, 2),
        "empty-row-cardinality",
        4,
        categories=(
            "empty-rows",
            "cardinality",
        ),
    )
    add(
        Packing(3, ((0,),), 0),
        "unused-universe-elements",
        2,
        categories=("isolated-element",),
    )
    add(
        Packing(2, ((0,), (1,), (0, 1)), -1),
        "negative-bound",
        5,
        categories=("negative-bound",),
    )
    add(
        Packing(1, ((0,),), 1 << 127),
        "wide-impossible-bound",
        0,
        categories=("128-bit-bound",),
    )
    edges = tuple((v, (v + 1) % 6) for v in range(6))
    cycle_rows = tuple(
        tuple(i for i, e in enumerate(edges) if v in e) for v in range(6)
    )
    add(
        Packing(6, cycle_rows, 3),
        "six-cycle",
        2,
        categories=(
            "challenge",
            "canonical-cycle",
        ),
    )
    add(
        X3C(6, ((0, 1, 2), (3, 4, 5), (0, 3, 4), (1, 2, 5))),
        "nontrivial",
        2,
        ("nontrivial",),
    )
    add(X3C(0, ()), "positive-minimal", 1, ("positive-minimal",), ("empty-instance",))
    add(X3C(3, ()), "negative-minimal", 0, ("negative-minimal",), ("isolated-element",))
    add(X3C(3, ((0, 1, 2),)), "one-triple", 1, categories=("unique-cover",))
    add(
        X3C(6, ((0, 1, 2),)),
        "missing-half-universe",
        0,
        categories=("isolated-element",),
    )
    add(
        X3C(6, tuple(combinations(range(6), 3))),
        "complete-six-elements",
        10,
        categories=(
            "challenge",
            "high-column-frequency",
        ),
    )
    gadget = ((0, 0, 0), (1, 1, 1), (0, 1, 1), (1, 0, 0))
    trap = ((0, 0, 0), (0, 1, 1), (1, 0, 0))
    add(
        Matching((2, 2, 2), gadget, 1),
        "nontrivial",
        6,
        ("nontrivial",),
        ("multiple-cardinalities",),
    )
    add(
        Matching((0, 0, 0), (), 0),
        "positive-minimal",
        1,
        ("positive-minimal",),
        ("empty-instance",),
    )
    add(
        Matching((0, 0, 0), (), 1),
        "negative-minimal",
        0,
        ("negative-minimal",),
        ("impossible-threshold",),
    )
    add(
        Matching((1, 0, 2), (), 0),
        "empty-part",
        1,
        categories=(
            "rectangular-parts",
            "empty-part",
        ),
    )
    add(
        Matching((2, 2, 2), tuple(product(range(2), repeat=3)), -1),
        "all-small-matchings",
        13,
        categories=(
            "negative-bound",
            "multiple-cardinalities",
        ),
    )
    add(
        Matching((2, 2, 2), gadget, 3),
        "above-part-capacity",
        0,
        categories=("impossible-threshold",),
    )
    add(
        Matching((2, 2, 2), trap, 2),
        "greedy-trap",
        1,
        categories=(
            "challenge",
            "greedy-trap",
        ),
    )
    add(
        Matching((3, 3, 3), tuple(product(range(3), repeat=3)), 3),
        "complete-three-parts",
        36,
        categories=(
            "challenge",
            "canonical-complete",
        ),
    )
    add(
        Matching((2, 2, 2), ((0, 0, 0), (1, 1, 1)), 1),
        "coordinate-ranges-disjoint",
        3,
        categories=("part-labels",),
    )
    add(Perfect(2, gadget), "nontrivial", 2, ("nontrivial",))
    add(
        Perfect(0, ()),
        "positive-minimal",
        1,
        ("positive-minimal",),
        ("empty-instance",),
    )
    add(
        Perfect(1, ()),
        "negative-minimal",
        0,
        ("negative-minimal",),
        ("isolated-element",),
    )
    add(Perfect(1, ((0, 0, 0),)), "one-triple", 1, categories=("unique-matching",))
    add(
        Perfect(2, ((0, 0, 0),)),
        "isolated-elements",
        0,
        categories=("isolated-element",),
    )
    add(
        Perfect(2, tuple(product(range(2), repeat=3))),
        "complete-two-parts",
        4,
        categories=("canonical-complete",),
    )
    add(
        Perfect(2, trap),
        "greedy-trap",
        1,
        categories=(
            "challenge",
            "greedy-trap",
        ),
    )
    add(
        Perfect(4, tuple(product(range(4), repeat=3))),
        "complete-four-parts",
        576,
        categories=(
            "challenge",
            "canonical-complete",
        ),
    )
    (ROOT / "fixtures/set_matching.json").write_text(
        json.dumps(
            dict(schema_version=1, family="sets-and-matching", cases=rows), indent=2
        )
        + "\n",
        encoding="utf-8",
    )
    invalid_path = ROOT / "invalid_fixtures.json"
    invalid = json.loads(invalid_path.read_text(encoding="utf-8"))
    known = {r["id"] for r in invalid["cases"]}

    def bad(p, name, field, value):
        identifier = p.kind + "/invalid/" + name
        if identifier not in known:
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

    bad(Packing(1, ((0,),), 0), "outside-universe", "sets", [[1]])
    bad(Packing(0, (), 0), "boolean-bound", "threshold", True)
    bad(X3C(3, ((0, 1, 2),)), "nonmultiple-universe", "universe", 4)
    bad(X3C(3, ((0, 1, 2),)), "short-row", "sets", [[0, 1]])
    bad(X3C(3, ((0, 1, 2),)), "duplicate-rows", "sets", [[0, 1, 2], [2, 1, 0]])
    bad(
        Matching((1, 1, 1), ((0, 0, 0),), 0),
        "boolean-coordinate",
        "triples",
        [[True, 0, 0]],
    )
    bad(
        Matching((1, 1, 1), ((0, 0, 0),), 0),
        "duplicate-triples",
        "triples",
        [[0, 0, 0], [0, 0, 0]],
    )
    bad(Perfect(1, ((0, 0, 0),)), "negative-part", "part_size", -1)
    bad(Perfect(1, ((0, 0, 0),)), "outside-part", "triples", [[0, 0, 1]])
    bad(
        Perfect(1, ((0, 0, 0),)), "duplicate-triples", "triples", [[0, 0, 0], [0, 0, 0]]
    )
    invalid_path.write_text(json.dumps(invalid, indent=2) + "\n", encoding="utf-8")
    print("Wrote", len(rows), "counted set/matching cases")


if __name__ == "__main__":
    main()
