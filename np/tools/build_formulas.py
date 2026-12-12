"""Generate complete parameter formulas for every registered variant/cell."""

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT.parent))
from np.formulas import formula_spec
from np.registry import catalog
from np.routing import route_registry,route_coverage,count_recovery_coverage,exact_variant_coverage,family_coverage


def main():
    path = ROOT / "reductions.json"
    registry = json.loads(path.read_text(encoding="utf-8"))
    entries = registry["implementations"]
    records = [formula_spec(entry) for entry in entries]
    for entry in entries:
        entry["parameter_formula_id"] = entry["id"]
        entry["parameter_formula_file"] = "reduction_formulas.json"
    path.write_text(json.dumps(registry,indent=2)+"\n",encoding="utf-8")
    frontier = registry["frontier"]
    selected = frontier.get("implemented_problem_ids")
    if selected is None:
        selected = [row["id"] for row in catalog()[:frontier["implemented_k"]]]
    square_k = len(selected)
    routes=route_registry()
    square_inputs = dict(data=registry, routes=routes, problem_ids=selected)
    coverage=route_coverage(square_k,**square_inputs)
    recovery=count_recovery_coverage(square_k,**square_inputs)
    normalized=exact_variant_coverage(square_k,**square_inputs)
    family_raw=family_coverage(data=registry,routes=routes)
    family_exact=family_coverage(exact=True,data=registry,routes=routes)
    del routes, square_inputs
    recover_cells={(c['source'],c['target']):c for c in recovery['cells']}
    routed={(c["source"],c["target"]):c for c in coverage["cells"]}
    from np.testing.fixtures import examples
    identity_keys={identifier:tuple(instance.parameters) for identifier,instance in examples().items()}
    cells = []
    for source in selected:
        for target in selected:
            variants = [r for r in records if (r["source"],r["target"]) == (source,target)]
            bijective = [r["id"] for r in variants if r["counting"] == "bijective"]
            decision = [r["id"] for r in variants if r["counting"] == "decision_only"]
            route_cell=routed[source,target]
            recover_cell=recover_cells[source,target]
            identity=route_cell["status"]=="identity"
            identity_parameters={key:key+"_s" for key in identity_keys[source]} if identity else {}
            cells.append({"source":source,"target":target,"bijective":bijective,"decision_only":decision,
                          'constant_factor':[r['id'] for r in variants if r['counting']=='constant_factor'],
                          'count_recovery_routes':recover_cell['composed_fallbacks'],
                          "composed_bijective":route_cell["composed_fallbacks"],"generic_identity":identity,
                          "identity_parameter_map":identity_parameters,
                          "decision_alternative_status":"recorded" if decision else
                          "no_separate_nondominated_count_changing_variant_recorded_bijection_also_preserves_decision"})
    data = {"schema_version":1,"snapshot":"2026-11-05","square_k":square_k,
            "selected_problem_ids":selected,"source_suffix":"_s",
            "destination_suffix":"_t","records":records,"cells":cells,
            'exact_variant_square':normalized,
            'composed_parameter_programs':'routes.json: every fallback stores the ordered exact source-statistic substitution program',
            'family_raw_square':family_raw,
            'family_exact_square':family_exact,
            "scope":"All implemented registered variants, not every conceivable or published reduction.",
            "verification":"Each audited instance checks symbolic evaluation and an independent arithmetic predictor against actual target parameters."}
    (ROOT / "reduction_formulas.json").write_text(json.dumps(data,indent=2)+"\n",encoding="utf-8")
    lines = ["# Exact source-to-destination parameter formulas", "",
             "Every registered variant has a complete destination parameter map below, in [JSON](reduction_formulas.json), and via an independent [executable predictor and expression evaluator](formulas.py). Every witness audit checks the actual emitted instance against both. `_s` means source; `_t` destination. CNF uses n,m,k,L; graphs use v and a/e. Actual k is maximum raw clause width, zero for no clauses; k_bound is an optional separate declaration.", "",
             "Object counts, identifier widths, numeric payload, fixed conventions and constant cases are distinct fields. Output construction resources and solver runtime are not inferred from object counts. These are exact formulas for the specified code, not literature-optimality certificates.", "",
             "`n,m,k` alone can be insufficient: splitting needs S from the clause-width histogram; the orientation selector needs minimum degree d; ILP circuits need signed row profiles; local-tuple gadgets need normalized arities; exact cover needs column frequencies; polarity ILPs need prefix conflict counts. These statistics are explicit rather than silently approximated with km or a worst-case graph density.", "",
             f"## Every K={square_k} selected ordered cell", "", "| Source | Destination | Bijective variants | Separate decision-only variants |", "|---|---|---|---|"]
    for cell in cells:
        pars = ", ".join("`"+s+"`" for s in cell["bijective"])
        if cell["composed_bijective"]:pars += ("; " if pars else "")+"composed: "+", ".join(cell["composed_bijective"])
        if cell["generic_identity"]:pars="Checked zero-hop identity; every target parameter equals its source parameter."
        if not pars:pars="No ordinary raw bijection registered"
        factors=cell['constant_factor']+cell['count_recovery_routes']
        if factors:pars+='; count-recovery track: '+', '.join(factors)
        decision = ", ".join("`"+s+"`" for s in cell["decision_only"]) or "No separate variant recorded; bijection also preserves decision."
        lines.append(f"| `{cell['source']}` | `{cell['target']}` | {pars} | {decision} |")
    lines += ["", "A larger count-changing identity control would be dominated by identity; none is invented merely to fill a column. Decision variants retain their exact fiber law. Counts and structural/rooting scenarios are part of the contract when comparing alternatives.", "",
              "For R02D, E_C(A) has the exact expression `e(l1)^T * product_(i=2..w-2) T(li) * (l(w-1) OR l(w), 1)^T`, with `T(0)=[[1,0],[1,1]]`, `T(1)=[[1,1],[1,1]]`, and e(b) the unit vector for bit b; short satisfied clauses contribute 1. This records auxiliary multiplicities rather than assuming a constant factor.", ""]
    for record in records:
        lines += ["## "+record["id"],"",f"`{record['source']}` → `{record['target']}`; **{record['counting']}**. Fiber per source witness: `{record['fiber_per_source_witness']}`.",""]
        for key,value in record["definitions"].items():
            lines.append(f"- `{key}` = {value}.")
        lines += ["", "| Applicable case | Destination parameter | Exact expression |", "|---|---|---|"]
        for case in record["cases"]:
            for parameter,expression in case["destination"].items():
                lines.append(f"| {case['condition']} | `{parameter}_t` | `{expression}` |")
        lines += ["", "Status: `"+record["optimality_status"]+"`.",""]
    (ROOT / "REDUCTION_FORMULAS.md").write_text("\n".join(lines)+"\n",encoding="utf-8")
    print(f"Recorded complete parameter maps for {len(records)} variants and {len(cells)} cells")


if __name__ == "__main__":
    main()
