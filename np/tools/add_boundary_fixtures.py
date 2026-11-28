"""Maintain small counted boundary cases; expected counts are explicit constants."""

import copy
import itertools as it
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT.parent))
from np.testing.fixtures import encode_instance
from np.lab import oracle_models
from np.model import CNF
from np.graphs import Graph
from np.tsp import TSP
from np.rubin import HamiltonianPath
from np.classic import BinaryILP, ExactCover
from np.set_cover import BoundedSetSystem
from np.families.models import (
    SubsetSum,
    Knapsack,
    Partition,
    MaxSAT,
    WeightedMaxSAT,
    Coloring,
    MaxCut,
    SteinerTree,
    DominatingSet,
    STPath,
)
from np.families.boolean import TripleFormula, CircuitSAT, TRIPLE_KINDS


def main():
    additions = []
    invalid = []

    def add(problem, name, p, count, *topics):
        actual = len(list(oracle_models(p)))
        if actual != count:
            raise AssertionError((problem, name, count, actual))
        additions.append(
            dict(
                id=problem + "/bva/" + name,
                problem=problem,
                instance=encode_instance(p),
                expected_count=count,
                roles=[],
                categories=list(topics),
                provenance=dict(
                    kind="project-derived",
                    description="Explicit mathematical expected count, independently checked by complete finite enumeration.",
                ),
            )
        )

    def bad(problem, name, p, field, value):
        encoded = copy.deepcopy(encode_instance(p))
        encoded["fields"][field] = value
        invalid.append(
            dict(
                id=problem + "/invalid/" + name,
                problem=problem,
                instance=encoded,
                expected_error="ValueError",
                categories=["invalid-input", name],
            )
        )

    maxbit = 1 << 127
    add(
        "subset-sum",
        "zero-items",
        SubsetSum((0, 0, 0), 0, 1, 1),
        8,
        "indexed-zeros",
        "target-zero",
        "free-choices",
    )
    add(
        "subset-sum",
        "duplicate-items",
        SubsetSum((2, 2), 2, 2, 2),
        2,
        "duplicates",
        "indexed-choices",
    )
    add(
        "subset-sum",
        "unreachable-target",
        SubsetSum((2, 2), 3, 2, 2),
        0,
        "infeasible-target",
    )
    add(
        "subset-sum",
        "128-bit-values",
        SubsetSum((0, maxbit), maxbit, 128, 128),
        2,
        "bit-boundary",
        "indexed-zeros",
    )
    add(
        "knapsack",
        "free-zero-items",
        Knapsack((0, 0), (0, 0), 0, 0, 1, 1, 1, 1),
        4,
        "zero-weight",
        "zero-profit",
        "free-choices",
    )
    add(
        "knapsack",
        "impossible-profit",
        Knapsack((0, 0), (0, 0), 0, 1, 1, 1, 1, 1),
        0,
        "infeasible-profit",
    )
    add(
        "knapsack",
        "128-bit-profit",
        Knapsack((0, 0), (maxbit, 0), 0, maxbit, 1, 128, 1, 128),
        2,
        "bit-boundary",
        "zero-weight",
    )
    add(
        "partition",
        "four-indexed-equal-items",
        Partition((1, 1, 1, 1), 1),
        3,
        "duplicates",
        "complementation",
        "indexed-choices",
    )
    add("partition", "odd-total", Partition((1, 2), 2), 0, "odd-total")
    add(
        "partition",
        "128-bit-equal-items",
        Partition((maxbit, maxbit), 128),
        1,
        "bit-boundary",
        "complementation",
    )
    triangle = Graph(3, ((0, 1), (0, 2), (1, 2)), False)
    for kind in (
        "graph-coloring",
        "3-coloring",
        "normalized-graph-coloring",
        "normalized-3-coloring",
    ):
        normalized = kind.startswith("normalized-")
        add(
            kind,
            "single-vertex",
            Coloring(Graph(1, (), False), 3, kind=kind),
            1 if normalized else 3,
            "singleton",
            "palette-symmetry",
        )
        add(
            kind,
            "edgeless-three",
            Coloring(Graph(3, (), False), 3, kind=kind),
            5 if normalized else 27,
            "free-choices",
            "palette-symmetry",
        )
        add(
            kind,
            "triangle",
            Coloring(triangle, 3, kind=kind),
            1 if normalized else 6,
            "complete-graph",
            "palette-symmetry",
        )
    for colors, n, expected in ((0, 0, 1), (0, 1, 0), (1, 2, 1)):
        add(
            "graph-coloring",
            f"palette-{colors}-vertices-{n}",
            Coloring(Graph(n, (), False), colors),
            expected,
            "palette-boundary",
            "zero-or-one-palette",
        )
    for k, expected in ((-1, 4), (0, 4), (2, 3), (3, 0)):
        add(
            "max-cut",
            "triangle-threshold-" + str(k),
            MaxCut(triangle, k),
            expected,
            "threshold-boundary",
            "complementation",
        )
    add(
        "max-cut",
        "edgeless-three",
        MaxCut(Graph(3, (), False), 0),
        4,
        "free-choices",
        "complementation",
    )
    add(
        "maxsat",
        "no-clauses",
        MaxSAT(CNF(3, ()), 0),
        8,
        "empty-conjunction",
        "unused-variables",
    )
    add(
        "maxsat",
        "no-clauses-positive-threshold",
        MaxSAT(CNF(3, ()), 1),
        0,
        "threshold-boundary",
        "empty-conjunction",
    )
    eight = tuple(it.product((-1, 1), (-2, 2), (-3, 3)))
    add(
        "maxsat",
        "all-eight-threshold-seven",
        MaxSAT(CNF(3, eight), 7),
        8,
        "complete-clause-set",
        "threshold-boundary",
    )
    add(
        "maxsat",
        "all-eight-threshold-eight",
        MaxSAT(CNF(3, eight), 8),
        0,
        "complete-clause-set",
        "threshold-boundary",
    )
    add(
        "weighted-partial-maxsat",
        "zero-soft-costs",
        WeightedMaxSAT(CNF(2, ((1,), ())), (0, 0), (False, False), 0, 1, 1),
        4,
        "zero-cost",
        "empty-clause",
        "unused-variables",
    )
    for budget, expected in ((maxbit - 1, 0), (maxbit, 2)):
        add(
            "weighted-partial-maxsat",
            "128-bit-empty-soft-" + str(expected),
            WeightedMaxSAT(CNF(1, ((),)), (maxbit,), (False,), budget, 128, 128),
            expected,
            "bit-boundary",
            "empty-clause",
            "budget-boundary",
        )
    for terminals, expected in (((), 7), ((0,), 6), ((0, 2), 4), ((0, 1, 2), 3)):
        add(
            "steiner-tree",
            "terminal-count-" + str(len(terminals)),
            SteinerTree(triangle, (1, 1, 1), terminals, 2, 1, 2),
            expected,
            "terminal-boundary",
            "nonminimal-trees",
        )
    add(
        "steiner-tree",
        "zero-cost-edges",
        SteinerTree(triangle, (0, 0, 0), (0, 2), 0, 1, 1),
        4,
        "zero-cost",
        "budget-boundary",
    )
    add(
        "steiner-tree",
        "insufficient-budget",
        SteinerTree(triangle, (1, 1, 1), (0, 2), 0, 1, 1),
        0,
        "budget-boundary",
    )
    for k, expected in ((0, 0), (1, 3), (3, 7), (4, 7)):
        add(
            "dominating-set",
            "triangle-threshold-" + str(k),
            DominatingSet(triangle, k),
            expected,
            "threshold-boundary",
            "nonminimal-subsets",
        )
    for k, expected in ((2, 0), (3, 1)):
        add(
            "dominating-set",
            "isolated-threshold-" + str(k),
            DominatingSet(Graph(3, (), False), k),
            expected,
            "isolated-vertices",
            "threshold-boundary",
        )
    add(
        "binary-ilp",
        "zero-row",
        BinaryILP(2, ((0, 0),), (0,), 1, 1),
        4,
        "zero-row",
        "free-choices",
    )
    add(
        "binary-ilp",
        "infeasible-zero-row",
        BinaryILP(2, ((0, 0),), (-1,), 1, 1),
        0,
        "zero-row",
        "infeasible-rhs",
    )
    add(
        "binary-ilp",
        "signed-128-bit-row",
        BinaryILP(2, ((maxbit, -maxbit),), (0,), 129, 1),
        3,
        "bit-boundary",
        "negative-coefficients",
    )
    add(
        "exact-cover",
        "indexed-empty-sets",
        ExactCover(0, ((), ())),
        4,
        "empty-universe",
        "indexed-empty-sets",
    )
    add(
        "exact-cover",
        "duplicate-singletons",
        ExactCover(1, ((0,), (0,))),
        2,
        "duplicates",
        "indexed-choices",
    )
    add(
        "set-cover",
        "empty-set-budget",
        BoundedSetSystem(0, ((), ()), 1),
        3,
        "empty-universe",
        "indexed-empty-sets",
        "threshold-boundary",
    )
    add(
        "set-cover",
        "duplicate-covering-sets",
        BoundedSetSystem(1, ((0,), (0,)), 2),
        3,
        "duplicates",
        "nonminimal-subsets",
    )
    add(
        "hitting-set",
        "empty-constraint",
        BoundedSetSystem(2, ((0,), (1,), (0, 1), ()), 2, "hitting-set"),
        0,
        "empty-constraint",
    )
    add(
        "hitting-set",
        "no-constraints",
        BoundedSetSystem(2, (), 1, "hitting-set"),
        3,
        "empty-conjunction",
        "threshold-boundary",
    )
    for directed, problem in (
        (True, "directed-hamiltonian-cycle"),
        (False, "undirected-hamiltonian-cycle"),
    ):
        add(
            problem,
            "singleton-no-cycle",
            Graph(1, (), directed),
            0,
            "singleton",
            "minimum-order",
        )
    add(
        "undirected-hamiltonian-cycle",
        "single-edge-no-cycle",
        Graph(2, ((0, 1),), False),
        0,
        "minimum-order",
    )
    add(
        "directed-hamiltonian-cycle",
        "complete-three",
        Graph(3, tuple((a, b) for a in range(3) for b in range(3) if a != b)),
        2,
        "complete-graph",
        "orientation",
    )
    for directed, problem, expected in (
        (True, "directed-hamiltonian-path", 6),
        (False, "undirected-hamiltonian-path", 3),
    ):
        graph = Graph(
            3, tuple((a, b) for a in range(3) for b in range(3) if a != b), directed
        )
        add(
            problem,
            "complete-three",
            HamiltonianPath(graph),
            expected,
            "complete-graph",
            "reversal",
        )
        add(
            problem,
            "singleton",
            HamiltonianPath(Graph(1, (), directed)),
            1,
            "singleton",
        )
    add(
        "st-directed-hamiltonian-path",
        "same-endpoints-nonsingleton",
        STPath(Graph(2, ((0, 1), (1, 0))), 0, 0),
        0,
        "endpoint-boundary",
    )
    weights = tuple(tuple(0 if a == b else 7 for b in range(3)) for a in range(3))
    add(
        "tsp",
        "max-weight-below-budget",
        TSP(weights, 20, 3, 5),
        0,
        "bit-boundary",
        "budget-boundary",
    )
    add(
        "tsp",
        "max-weight-exact-budget",
        TSP(weights, 21, 3, 5),
        1,
        "bit-boundary",
        "budget-boundary",
    )
    add(
        "tsp",
        "zero-cost-triangle",
        TSP(((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 1, 1),
        1,
        "zero-cost",
        "budget-boundary",
    )
    for kind in TRIPLE_KINDS:
        add(
            kind,
            "unused-variables",
            TripleFormula(3, (), kind),
            4 if kind.startswith("normalized-") else 8,
            "empty-conjunction",
            "unused-variables",
        )
    for kind in ("1-in-3sat", "positive-1-in-3sat"):
        add(
            kind,
            "repeated-occurrence",
            TripleFormula(2, ((1, 1, 2),), kind),
            1,
            "repeated-literal",
        )
    add(
        "1-in-3sat",
        "opposite-literals",
        TripleFormula(2, ((1, -1, 2),)),
        2,
        "opposite-literals",
        "unused-choice",
    )
    add(
        "nae-3sat",
        "tautological-triple",
        TripleFormula(1, ((1, -1, 1),), "nae-3sat"),
        2,
        "opposite-literals",
        "free-choices",
    )
    add(
        "circuit-sat",
        "empty-and",
        CircuitSAT(0, (("and", ()),), 0),
        1,
        "zero-fanin",
        "constant-output",
    )
    add(
        "circuit-sat",
        "empty-or",
        CircuitSAT(0, (("or", ()),), 0),
        0,
        "zero-fanin",
        "constant-output",
    )
    add(
        "circuit-sat",
        "xor-identical-inputs",
        CircuitSAT(1, (("xor", (0, 0)),), 1),
        0,
        "repeated-wire",
    )
    add(
        "circuit-sat",
        "unreachable-gate",
        CircuitSAT(3, (("not", (2,)),), 0),
        4,
        "unreachable-gates",
        "unused-variables",
    )
    bad("sat", "zero-literal", CNF(1, ((1,),)), "clauses", [[0]])
    bad("sat", "literal-out-of-range", CNF(1, ((1,),)), "clauses", [[2]])
    bad("sat", "boolean-variable-count", CNF(1, ()), "nvars", True)
    bad("directed-hamiltonian-cycle", "self-loop", Graph(1, ()), "edges", [[0, 0]])
    bad(
        "undirected-hamiltonian-cycle",
        "invalid-endpoint",
        Graph(1, (), False),
        "edges",
        [[0, 1]],
    )
    bad("subset-sum", "item-overflow", SubsetSum((1,), 1, 1, 1), "items", [2])
    bad("subset-sum", "boolean-item", SubsetSum((1,), 1, 1, 1), "items", [True])
    bad(
        "knapsack",
        "negative-weight",
        Knapsack((1,), (1,), 1, 1, 1, 1, 1, 1),
        "weights",
        [-1],
    )
    bad("partition", "zero-item", Partition((1,), 1), "items", [0])
    bad(
        "binary-ilp",
        "signed-coefficient-overflow",
        BinaryILP(1, ((1,),), (1,), 2, 2),
        "matrix",
        [[2]],
    )
    bad(
        "circuit-sat",
        "forward-reference",
        CircuitSAT(1, (("not", (0,)),), 1),
        "gates",
        [["not", [1]]],
    )
    bad(
        "positive-nae-3sat",
        "repeated-vertex",
        TripleFormula(3, ((1, 2, 3),), "positive-nae-3sat"),
        "clauses",
        [[1, 1, 2]],
    )
    bad(
        "weighted-partial-maxsat",
        "weight-overflow",
        WeightedMaxSAT(CNF(1, ((1,),)), (1,), (False,), 0, 1, 1),
        "weights",
        [2],
    )
    by_problem = {}
    for path in (ROOT / "fixtures").glob("*.json"):
        data = json.loads(path.read_text(encoding="utf-8"))
        for row in data["cases"]:
            by_problem[row["problem"]] = path
    for path in set(by_problem.values()):
        data = json.loads(path.read_text(encoding="utf-8"))
        extra = [r for r in additions if by_problem[r["problem"]] == path]
        ids = {r["id"] for r in extra}
        data["cases"] = [r for r in data["cases"] if r["id"] not in ids] + extra
        path.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    (ROOT / "invalid_fixtures.json").write_text(
        json.dumps(dict(schema_version=1, cases=invalid), indent=2) + "\n",
        encoding="utf-8",
    )
    print("Counted boundary cases:", len(additions), "invalid encodings:", len(invalid))


if __name__ == "__main__":
    main()
