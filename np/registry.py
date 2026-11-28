"""Ranked matrix reporting. Missing cells remain explicit, even for k=100."""

import csv
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def catalog() -> list[dict[str, str]]:
    with (ROOT / "ranked_catalog.csv").open(encoding="utf-8", newline="") as stream:
        rows = list(csv.DictReader(stream))
    if [int(row["rank"]) for row in rows] != list(range(1, len(rows) + 1)):
        raise ValueError("catalog ranks must be consecutive")
    if len({row["id"] for row in rows}) != len(rows):
        raise ValueError("catalog IDs must be unique")
    return rows


def registry() -> dict:
    return json.loads((ROOT / "reductions.json").read_text(encoding="utf-8"))


def build_reduction(variant_id: str, instance):
    """Dispatch only explicitly registered constructors; no reduction routing."""
    from . import hamiltonian, reductions, tsp, rubin, classic
    entries = [r for r in registry()["implementations"] if r["id"] == variant_id]
    if len(entries) != 1:
        raise ValueError("unknown or ambiguous reduction variant")
    entry = entries[0]
    constructors = {name: getattr(module, name) for module, names in (
        (reductions, ("identity", "cnf_to_3cnf", "threecnf_to_cnf")),
        (hamiltonian, ("graph_identity", "cycle_to_cnf", "cnf_to_directed_cycle", "cnf_to_undirected_cycle",
                       "directed_to_undirected", "undirected_to_directed", "undirected_to_directed_bijective")),
        (tsp, ("hamiltonian_to_tsp","tsp_to_cnf"))) for name in names}
    constructors["path_to_cycle"] = rubin.path_to_cycle
    from .classic_sizes import FUNCTIONS
    constructors.update({name:getattr(classic,name) for name in FUNCTIONS})
    from . import set_cover,set_sizes
    constructors.update({name:getattr(set_cover,name) for name in set_sizes.FUNCTIONS})
    from .transforms import CONSTRUCTORS
    from .encodings.functional import domain_to_cnf
    constructors.update(CONSTRUCTORS)
    constructors['domain_to_cnf']=domain_to_cnf
    from .lab import relation_ids
    if entry['source'] not in relation_ids(instance):raise ValueError('instance witness relation does not match registered source ID')
    result = constructors[entry["function"]](instance, **entry.get("options", {}))
    if (result.source_id, result.target_id, result.counting) != (entry["source"], entry["target"], entry["counting"]):
        raise AssertionError("constructor disagrees with registry contract")
    if result.counting=='constant_factor':
        from .reductions import count_factor
        from .counting_contracts import registry_factor
        if count_factor(result)!=registry_factor(entry,instance):raise AssertionError('constructor disagrees with registered counting factor')
    from .formulas import predict_parameters
    if result.target.parameters != predict_parameters(entry, instance):
        raise AssertionError("constructor disagrees with independent parameter formulas")
    return result


def matrix(k: int) -> dict:
    ranked = catalog()
    if not 1 <= k <= len(ranked):
        raise ValueError(f"k must be between 1 and {len(ranked)}")
    selected = [row["id"] for row in ranked[:k]]
    data = registry()
    implementations = data["implementations"]
    cells = []
    for source in selected:
        for target in selected:
            variants = [item for item in implementations
                        if item["source"] == source and item["target"] == target]
            tested = [item for item in variants if item["status"] == "tested" and item["direct"]]
            cells.append({
                "source": source, "target": target,
                "direct_status": "tested" if tested else "missing_implementation",
                "variants": [item["id"] for item in tested],
                "bijective_tested": any(item["counting"] == "bijective" for item in tested),
                "parameter_formulas": [item.get("parameter_formula_id") for item in tested],
            })
    return {
        "k": k, "ordered_cells": k * k, "problems": selected,
        "tested_direct_cells": sum(cell["direct_status"] == "tested" for cell in cells),
        "optimality_audit_complete": bool(data["frontier"]["best_known_optimality_audit_complete"]
                                           and k <= data["frontier"]["implemented_k"]),
        "cells": cells,
    }


def expansion_gate(k: int, *, data: dict | None = None) -> dict:
    """Report eligibility, never mutate the active square.

    The revised policy permits reviewed bijective compositions. Factors,
    projections, unreviewed paths and missing evidence do not pass.
    """
    ranked = catalog()
    if not 1 <= k <= len(ranked):
        raise ValueError("candidate k is outside the ranked catalog")
    data = registry() if data is None else data
    from .routing import route_coverage,count_recovery_coverage,exact_variant_coverage
    coverage=route_coverage(k,data=data)
    blocked=[{"source":cell["source"],"target":cell["target"],
              "reason":"missing certified bijection or reviewed composed fallback"}
             for cell in coverage["cells"] if cell["status"]=="missing"]
    recovery=count_recovery_coverage(k,data=data);exact=exact_variant_coverage(k,data=data)
    recovery_ok=all(c['status']!='missing' for c in recovery['cells'])
    exact_ok=all(c['status']!='missing' for c in exact['cells'])
    return {"candidate_k": k, "parsimony_passed": not blocked, "blocked_cells": blocked,
            'count_recovery_passed':recovery_ok,'exact_variant_parsimony_passed':exact_ok,
            'expansion_passed':recovery_ok and exact_ok,'count_recovery_coverage':recovery,'exact_variant_coverage':exact,
            "active_k_unchanged": data["frontier"]["implemented_k"],
            "obstruction_is_a_pass": False,
            "reviewed_composition_is_a_pass":True,"coverage":coverage,
            "note": "Parsimony eligibility alone does not certify efficiency or complete the technique-transfer ledger."}
