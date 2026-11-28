"""Portable, counted problem cases shared by tests, examples and benchmarks."""

from dataclasses import dataclass, fields, is_dataclass
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def model_types():
    from np.model import CNF
    from np.graphs import Graph
    from np.tsp import TSP
    from np.rubin import HamiltonianPath
    from np.classic import BinaryILP, VertexSubset, ExactCover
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

    from np.families.boolean import TripleFormula, CircuitSAT
    from np.families.linear import PseudoBoolean
    from np.families.quadratic import QUBO
    from np.families.csp import FiniteCSP
    from np.families.color_lists import ListColoring3, Precoloring3
    from np.families.graph_maps import GraphMapping

    from np.families.set_matching import SetPacking, ExactThreeCover, ThreeMatching, PerfectThreeMatching

    from np.families.deletions import GraphDeletion
    from np.families.partitions import CliquePartition
    from np.families.walks import LongestWalk

    classes = (
        LongestWalk,
        CliquePartition,
        GraphDeletion,
        SetPacking, ExactThreeCover, ThreeMatching, PerfectThreeMatching,
        ListColoring3,
        Precoloring3,
        GraphMapping,
        PseudoBoolean,
        QUBO,
        FiniteCSP,
        TripleFormula,
        CircuitSAT,
        CNF,
        Graph,
        TSP,
        HamiltonianPath,
        BinaryILP,
        VertexSubset,
        ExactCover,
        BoundedSetSystem,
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
    return {cls.__name__: cls for cls in classes}


def encode_instance(value):
    if is_dataclass(value):
        if type(value).__name__ not in model_types():
            raise TypeError("model has no registered portable fixture codec")
        return dict(
            model=type(value).__name__,
            fields={
                f.name: encode_instance(getattr(value, f.name)) for f in fields(value)
            },
        )
    if isinstance(value, tuple):
        return [encode_instance(x) for x in value]
    if value is None or type(value) in (int, bool, str):
        return value
    raise TypeError("unsupported fixture value")


def decode_instance(value):
    if isinstance(value, list):
        return tuple(decode_instance(x) for x in value)
    if isinstance(value, dict):
        if set(value) != {"model", "fields"} or value["model"] not in model_types():
            raise ValueError("unknown fixture model or fields")
        cls = model_types()[value["model"]]
        required = {f.name for f in fields(cls)}
        if set(value["fields"]) != required:
            raise ValueError("fixture must specify every model field")
        return cls(**{k: decode_instance(v) for k, v in value["fields"].items()})
    if value is None or type(value) in (int, bool, str):
        return value
    raise ValueError("unsupported fixture value")


@dataclass(frozen=True)
class Case:
    id: str
    problem: str
    instance: object
    expected_count: int
    roles: tuple
    categories: tuple
    provenance: dict


def cases():
    from np.lab import relation_ids

    result = {}
    for path in sorted((ROOT / "fixtures").glob("*.json")):
        data = json.loads(path.read_text(encoding="utf-8"))
        if data["schema_version"] != 1:
            raise ValueError("unsupported fixture schema")
        for row in data["cases"]:
            identifier = row["id"]
            count = row["expected_count"]
            instance = decode_instance(row["instance"])
            if identifier in result or type(count) is not int or count < 0:
                raise ValueError("duplicate fixture ID or invalid count")
            if row["problem"] not in relation_ids(instance):
                raise ValueError("fixture relation mismatch")
            result[identifier] = Case(
                identifier,
                row["problem"],
                instance,
                count,
                tuple(row["roles"]),
                tuple(row["categories"]),
                row["provenance"],
            )
    if not result:
        raise ValueError("fixture library must not be empty")
    return result


def examples(role="nontrivial"):
    result = {}
    for case in cases().values():
        if role in case.roles:
            if case.problem in result:
                raise ValueError("ambiguous fixture role for a problem")
            result[case.problem] = case.instance
    return result


def boundary_examples(satisfiable):
    return examples("positive-minimal" if satisfiable else "negative-minimal")
