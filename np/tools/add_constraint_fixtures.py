"""Hand-counted portable boundaries for PB, QUBO and explicit CSP."""

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT.parent))
from np.families.linear import PseudoBoolean as PB
from np.families.quadratic import QUBO
from np.families.csp import FiniteCSP as CSP
from np.testing.fixtures import encode_instance
from np.lab import oracle_models


def main():
    rows = []

    def add(problem, name, p, expected, role=(), categories=()):
        if len(list(oracle_models(p))) != expected:
            raise AssertionError((problem, name, expected))
        rows.append(
            dict(
                id=problem + "/" + name,
                problem=problem,
                instance=encode_instance(p),
                expected_count=expected,
                roles=list(role),
                categories=list(categories),
                provenance=dict(
                    kind="project-derived",
                    description="Explicit small constraint instance with hand-expected count checked by independent assignment product.",
                ),
            )
        )

    pb = "pseudo-boolean-sat"
    qubo = "qubo-threshold"
    add(
        pb,
        "nontrivial",
        PB(3, ((1, 1, 0), (0, 1, -1)), ("=", ">="), (1, 0), 2, 2),
        3,
        ("nontrivial",),
    )
    add(
        pb,
        "positive-minimal",
        PB(0, (), (), (), 1, 1),
        1,
        ("positive-minimal",),
        ("empty-conjunction",),
    )
    add(
        pb,
        "negative-minimal",
        PB(0, ((),), ("=",), (1,), 1, 2),
        0,
        ("negative-minimal",),
        ("zero-row",),
    )
    add(
        pb,
        "unused-variables",
        PB(3, (), (), (), 1, 1),
        8,
        categories=("free-variable",),
    )
    add(
        pb,
        "opposite-rows",
        PB(1, ((1,), (1,)), ("<=", ">="), (0, 1), 2, 2),
        0,
        categories=("contradictory",),
    )
    add(
        pb,
        "minimum-signed-negation",
        PB(1, ((-128,),), (">=",), (-128,), 8, 8),
        2,
        categories=("bit-width",),
    )
    add(
        qubo,
        "nontrivial",
        QUBO(3, (-1, -1, 0), ((0, 1, 2),), 0, -1, 3, 1, 2),
        4,
        ("nontrivial",),
    )
    add(
        qubo,
        "positive-minimal",
        QUBO(0, (), (), 0, 0, 1, 1, 1),
        1,
        ("positive-minimal",),
        ("constant",),
    )
    add(
        qubo,
        "negative-minimal",
        QUBO(0, (), (), 1, 0, 1, 2, 1),
        0,
        ("negative-minimal",),
        ("constant",),
    )
    add(
        qubo,
        "all-feasible",
        QUBO(3, (0, 0, 0), (), 0, 0, 1, 1, 1),
        8,
        categories=("unused-variables",),
    )
    add(
        qubo,
        "diagonal-and-cancelling-pairs",
        QUBO(2, (0, 0), ((0, 0, 1), (0, 1, 1), (1, 0, -1)), 0, 0, 3, 1, 1),
        2,
        categories=("normalization",),
    )
    add(
        qubo,
        "negative-quadratic",
        QUBO(2, (0, 0), ((0, 1, -1),), 0, -1, 2, 1, 2),
        1,
        categories=("negative-coefficient",),
    )
    for kind in ("finite-csp", "binary-csp"):
        p = CSP(((2, 7), (1, 9), (5,)), (((0, 1), ((2, 9), (7, 1))),), kind)
        if kind == "finite-csp":
            p = CSP(
                ((0, 1), (0, 1), (4, 9)),
                (((0, 1, 2), ((0, 0, 4), (0, 1, 9), (1, 0, 9), (1, 1, 4))),),
            )
        add(kind, "nontrivial", p, 4 if kind == "finite-csp" else 2, ("nontrivial",))
        add(
            kind,
            "positive-minimal",
            CSP((), (), kind),
            1,
            ("positive-minimal",),
            ("empty-conjunction",),
        )
        add(
            kind,
            "negative-minimal",
            CSP((), (((), ()),), kind),
            0,
            ("negative-minimal",),
            ("zero-arity-false",),
        )
        add(kind, "empty-domain", CSP(((),), (), kind), 0, categories=("empty-domain",))
        add(
            kind,
            "duplicate-table-rows",
            CSP(((0, 1),), (((0,), ((1,), (1,))),), kind),
            1,
            categories=("duplicate",),
        )
        add(
            kind,
            "repeated-scope",
            CSP(((0, 1),), (((0, 0), ((0, 0), (0, 1), (1, 1))),), kind),
            2,
            categories=("repetition",),
        )
        add(
            kind,
            "unused-labels",
            CSP(((3, 9), (1 << 128,)), (), kind),
            2,
            categories=("free-variable", "bit-width"),
        )
        add(
            kind,
            "zero-arity-true",
            CSP((), (((), ((),)),), kind),
            1,
            categories=("zero-arity-true",),
        )
    path = ROOT / "fixtures/constraints.json"
    path.write_text(
        json.dumps(dict(schema_version=1, family="constraints", cases=rows), indent=2)
        + "\n",
        encoding="utf-8",
    )
    print("Wrote", len(rows), "counted constraint cases")
    invalid_path = ROOT / "invalid_fixtures.json"
    invalid = json.loads(invalid_path.read_text(encoding="utf-8"))
    known = {row["id"] for row in invalid["cases"]}

    def bad(problem, name, p, field, value):
        identifier = problem + "/invalid/" + name
        if identifier in known:
            return
        encoded = encode_instance(p)
        encoded["fields"][field] = value
        invalid["cases"].append(
            dict(
                id=identifier,
                problem=problem,
                instance=encoded,
                expected_error="ValueError",
                categories=["invalid-input", name],
            )
        )

    bad(
        pb,
        "unknown-row-relation",
        PB(1, ((1,),), ("<=",), (0,), 2, 1),
        "relations",
        ["<"],
    )
    bad(
        pb,
        "signed-coefficient-overflow",
        PB(1, ((1,),), ("<=",), (0,), 2, 1),
        "matrix",
        [[2]],
    )
    bad(
        qubo,
        "quadratic-variable-outside-universe",
        QUBO(1, (0,), (), 0, 0, 2, 1, 1),
        "quadratic",
        [[0, 1, 1]],
    )
    bad(
        qubo,
        "diagonal-aggregation-overflow",
        QUBO(1, (1,), (), 0, 0, 2, 1, 1),
        "quadratic",
        [[0, 0, 1]],
    )
    for kind in ("finite-csp", "binary-csp"):
        bad(
            kind,
            "table-value-outside-domain",
            CSP(((0,),), (), kind),
            "tables",
            [[[0], [[1]]]],
        )
    bad(
        "binary-csp",
        "ternary-constraint",
        CSP(((0,),) * 3, (), "binary-csp"),
        "tables",
        [[[0, 1, 2], [[0, 0, 0]]]],
    )
    invalid_path.write_text(json.dumps(invalid, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
