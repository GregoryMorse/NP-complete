"""Explicit composed reductions and reviewed fallbacks over primitive edges.

Reachability, a parsimonious composition, and a best-known efficiency audit are
different claims. This module deliberately keeps them separate.
"""

import json
from functools import lru_cache
from dataclasses import asdict
from pathlib import Path

from .formulas import entry_for_reduction,evaluate_formula,formula_spec
from .reductions import Reduction

ROOT = Path(__file__).resolve().parent
REQUIRED = ("witness_argument_recorded","boundary_tests_passed","counting_tests_passed")


def certified_primitive(entry):
    return (entry.get("direct") is True and entry.get("status") == "tested"
            and entry.get("counting") == "bijective" and all(entry.get(k) is True for k in REQUIRED)
            and isinstance(entry.get('positive_fixture'),str) and entry.get('positive_counting_passed') is True)


def certified_recoverable(entry):
    from .counting_contracts import factor_contract
    return certified_primitive(entry) or (entry.get('direct') is True and entry.get('status')=='tested'
        and entry.get('counting')=='constant_factor' and factor_contract(entry) is not None
        and entry.get('uniform_fiber_proved') is True
        and all(entry.get(k) is True for k in REQUIRED)
        and isinstance(entry.get('positive_fixture'),str) and entry.get('positive_counting_passed') is True
        and isinstance(entry.get('strict_fixture'),str) and entry.get('strict_counting_passed') is True)


def route_registry():
    return json.loads((ROOT / "routes.json").read_text(encoding="utf-8"))


@lru_cache(maxsize=2)
def _route_index(mtime_ns,size):
    # Private immutable use only; public route_registry returns a fresh object.
    return {r['id']:r for r in route_registry()['routes']}


def _identity(problem,problem_id):
    from .lab import relation_ids
    try:valid=problem_id in relation_ids(problem)
    except (TypeError,AttributeError):valid=False
    if not valid:
        raise ValueError("identity requires an implemented relation with matching ID")
    def checked(witness):
        if not problem.accepts(witness): raise ValueError("invalid identity witness")
        return tuple(witness)
    return Reduction("identity:"+problem_id,problem_id,problem_id,problem,problem,"bijective",problem.size,
                     checked,checked,{"direct":True,"steps":[],"parameter_map":"identity"})


def compose_reductions(stages,*,variant_ids=None):
    """Compose actual matching instances; encode forward, decode backward."""
    stages = tuple(stages)
    if len(stages)<2: raise ValueError("composition requires two stages; use build_path for identity or one edge")
    ids = tuple(variant_ids) if variant_ids is not None else tuple(r.id for r in stages)
    if len(ids) != len(stages): raise ValueError("stage/ID length mismatch")
    for left,right in zip(stages,stages[1:]):
        if left.target_id != right.source_id or left.target != right.source:
            raise ValueError("composition requires matching relation AND intermediate instance")
    snapshots,program = [],[]
    for identifier,stage in zip(ids,stages):
        if stage.target.size != stage.predicted_size:
            raise AssertionError("intermediate exact size map failed")
        entry = entry_for_reduction(stage)
        if entry is None: raise ValueError("primitive lacks an auditable parameter formula")
        spec = formula_spec(entry)
        if evaluate_formula(spec,entry,stage.source) != stage.target.parameters:
            raise AssertionError("intermediate parameter formula failed")
        program.append({"variant":identifier,"formula":spec})
        shape = {}
        if hasattr(stage.source,"clauses"):
            from collections import Counter
            widths=list(map(len,stage.source.clauses))
            shape={"width_histogram":dict(Counter(widths)),"empty_clauses":widths.count(0),
                   "S":sum(max(w-3,0) for w in widths)}
            if entry.get("function") == "threecnf_to_deletion" and entry.get("options", {}).get("arc_division"):
                from .encodings.deletion_sizes import incoming_statistics

                statistics = incoming_statistics(stage.source)
                shape.update(A=statistics["A"], z=statistics["z"])
        else:
            graph=getattr(stage.source,"graph",stage.source)
            if hasattr(graph,"adjacency"):
                shape={"minimum_degree_or_outdegree":min(map(len,graph.adjacency),default=0)}
        snapshots.append({"variant":identifier,"source_parameters":stage.source.parameters,"source_shape_statistics":shape,
                          "target_parameters":stage.target.parameters,
                          "predicted_size":asdict(stage.predicted_size)})
    bijective = all(r.counting == "bijective" and r.encode is not None for r in stages)
    recoverable=all(r.counting in ('bijective','constant_factor') and r.encode is not None for r in stages)
    from .reductions import count_factor
    from math import prod
    factor=prod(count_factor(r) for r in stages) if recoverable else None
    def encode(witness):
        if not stages[0].source.accepts(witness): raise ValueError("invalid original witness")
        result = tuple(witness)
        for stage in stages:
            result = stage.encode(result)
            if not stage.target.accepts(result): raise AssertionError("invalid intermediate encoding")
        return result
    def decode(witness):
        if not stages[-1].target.accepts(witness): raise ValueError("invalid final witness")
        result = tuple(witness)
        for stage in reversed(stages):
            result = stage.decode(result)
            if not stage.source.accepts(result): raise AssertionError("invalid intermediate decoding")
        return result
    from .reductions import has_tagged_witnesses, encode_with_tag, decode_with_tag
    tagged = (recoverable and not bijective
              and all(has_tagged_witnesses(stage) for stage in stages))

    def encode_tagged(witness, tag):
        if type(tag) is not int or not 0 <= tag < factor:
            raise ValueError("invalid composed witness tag")
        # Mixed radix: the first stage is the most significant coordinate.
        tags = []
        for stage in reversed(stages):
            tag, digit = divmod(tag, count_factor(stage))
            tags.append(digit)
        result = tuple(witness)
        for stage, digit in zip(stages, reversed(tags)):
            result = encode_with_tag(stage, result, digit)
        return result

    def decode_tagged(witness):
        result, tag, place = tuple(witness), 0, 1
        for stage in reversed(stages):
            result, digit = decode_with_tag(stage, result)
            tag += place * digit
            place *= count_factor(stage)
        return result, tag
    return Reduction("composed:"+">".join(ids),stages[0].source_id,stages[-1].target_id,
                     stages[0].source,stages[-1].target,"bijective" if bijective else "constant_factor" if recoverable else "decision_only",
                     stages[-1].predicted_size,decode,encode if recoverable else None,
                     {"direct":False,"steps":list(ids),"formula_program":program,"parameter_snapshots":snapshots,
                      "count_factor":factor,
                      "fiber_law":str(factor) if recoverable else
                      "sum over compatible intermediate witnesses of downstream fiber multiplicities; not generally a product of global factors"},
                     encode_tagged if tagged else None, decode_tagged if tagged else None)


def build_path(source_id,steps,instance):
    """Explicit execution; no hidden routing or solver dispatch."""
    from .registry import build_reduction
    steps = tuple(steps)
    if not steps: return _identity(instance,source_id)
    stages,current,current_id = [],instance,source_id
    for identifier in steps:
        stage = build_reduction(identifier,current)
        if stage.source_id != current_id: raise ValueError("source relation mismatch in path")
        stages.append(stage)
        current,current_id = stage.target,stage.target_id
    return stages[0] if len(stages)==1 else compose_reductions(stages,variant_ids=steps)


def build_route(route_id,instance):
    stat=(ROOT/'routes.json').stat()
    record=_route_index(stat.st_mtime_ns,stat.st_size).get(route_id)
    if record is None:raise ValueError('unknown route')
    result = build_path(record["source"],record["steps"],instance)
    if result.target_id != record["target"]: raise AssertionError("route target mismatch")
    if result.counting != record["counting"]: raise AssertionError("route counting mismatch")
    if result.counting=='constant_factor':
        from .reductions import count_factor
        from .counting_contracts import evaluated_route_factor,validate_factor_fields
        from .registry import registry
        lookup={r['id']:r for r in registry()['implementations']}
        entries=[lookup[i] for i in record['steps']]
        if not validate_factor_fields(record,entries):raise AssertionError('route factor program mismatch')
        snapshots=(result.metadata or {}).get('parameter_snapshots',[])
        if count_factor(result)!=evaluated_route_factor(record,snapshots):raise AssertionError('route factor mismatch')
    if "closed_form" in record:
        calculated = evaluate_formula(record["closed_form"],{"function":"composed_route"},instance)
        if result.target.parameters != calculated:
            raise AssertionError("flattened source-to-final parameter formula failed")
    return result


def approved_fallback(record,data):
    """Conservative current policy: reviewed missing-direct fallbacks only.

    Cost frontiers with a competing direct implementation require a scenario
    comparison, not a shortest-hop guess. Such routes remain explicit research
    alternatives until a comparison certificate is available.
    """
    if not (record.get("admission") == "fallback" and record.get("counting") == "bijective"
            and record.get("status") == "tested" and all(record.get(k) is True for k in REQUIRED)
            and record.get("review_basis") == "no_direct_bijection_in_current_registry"
            and record.get("review_scope") == "registered_implementations_only"
            and (record.get("closed_form") or record.get("parameter_program"))):
        return False
    entries = {r["id"]:r for r in data["implementations"]}
    steps = record.get("steps",[])
    if len(steps)<2: return False
    current = record["source"]
    for identifier in steps:
        edge = entries.get(identifier)
        if edge is None or not certified_primitive(edge) or edge["source"] != current:
            return False
        current = edge["target"]
    if current != record["target"]: return False
    if record.get('parameter_program'):
        expected=[{'variant':identifier,'formula':formula_spec(entries[identifier])} for identifier in steps]
        if record['parameter_program']!=expected:return False
    if any(certified_primitive(r) and (r["source"],r["target"]) == (record["source"],record["target"])
           for r in entries.values()):
        return False  # New direct implementation: compare rather than silently prefer this route.
    return True


def approved_count_fallback(record,data):
    if record.get('counting')=='bijective':return approved_fallback(record,data)
    if not (record.get('counting')=='constant_factor' and record.get('admission')=='count_recovery_fallback'
            and record.get('status')=='tested' and all(record.get(k) is True for k in REQUIRED)
            and record.get('review_scope')=='registered_implementations_only'
            and record.get('review_basis')=='no_direct_count_recovery_in_current_registry'
            and record.get('uniform_fiber_proved') is True):return False
    lookup={r['id']:r for r in data['implementations']};current=record['source']
    steps=record.get('steps',[])
    if len(steps)<2:return False
    if any(certified_recoverable(e) and (e['source'],e['target'])==(record['source'],record['target']) for e in lookup.values()):return False
    for identifier in steps:
        edge=lookup.get(identifier)
        if edge is None or not certified_recoverable(edge) or edge['source']!=current:return False
        current=edge['target']
    expected=[dict(variant=i,formula=formula_spec(lookup[i])) for i in steps]
    from .counting_contracts import validate_factor_fields
    return current==record['target'] and validate_factor_fields(record,[lookup[i] for i in steps]) and record.get('parameter_program')==expected


def route_coverage(k,*,data=None,routes=None,recoverable=False,normalized=False,problem_ids=None):
    from .registry import catalog,registry
    ranked = catalog()
    if problem_ids is None and not 1<=k<=len(ranked): raise ValueError("K outside ranked catalog")
    data = registry() if data is None else data
    routes = route_registry() if routes is None else routes
    selected = [row['id'] for row in ranked[:k]] if problem_ids is None else list(problem_ids)
    if len(selected)!=k or not selected or len(set(selected))!=k:raise ValueError('explicit family selection needs unique problem IDs')
    if normalized:
        variants={r['raw_id']:r['id'] for r in data.get('explicit_variant_nodes',[])}
        selected=[variants.get(s,s) for s in selected]
    eligible=certified_recoverable if recoverable else certified_primitive
    primitives = [r for r in data["implementations"] if eligible(r)]
    implemented_relations = {r[key] for r in primitives for key in ("source","target")}
    fallback_policy=approved_count_fallback if recoverable else approved_fallback
    fallbacks = [r for r in routes["routes"] if fallback_policy(r,data)]
    cells = []
    for source in selected:
        for target in selected:
            direct = [r["id"] for r in primitives if (r["source"],r["target"]) == (source,target)]
            composed = [r["id"] for r in fallbacks if (r["source"],r["target"]) == (source,target)]
            status = ("direct" if direct else "identity" if source==target and source in implemented_relations
                      else "composed_fallback" if composed else "missing")
            cells.append({"source":source,"target":target,"status":status,
                          "direct_variants":direct,"composed_fallbacks":composed})
    covered=sum(c['status']!='missing' for c in cells)
    return {"k":k,"ordered_cells":k*k,'covered_cells':covered,
            **{('count_recovery_covered_cells' if recoverable else 'parsimony_covered_cells'):covered},
            "counting_track":'recoverable_uniform_fiber' if recoverable else 'ordinary_bijection',
            "problem_variants":'explicit_normalized_variants' if normalized else 'raw_ranked',
            'selection':'ranked_prefix' if problem_ids is None else 'explicit_family_set',
            "direct_cells":sum(c["status"]=="direct" for c in cells),
            "composed_fallback_cells":sum(c["status"]=="composed_fallback" for c in cells),
            "generic_identity_cells":sum(c["status"]=="identity" for c in cells),"cells":cells,
            "efficiency_scope":"reviewed registry; neither shortest hops nor global literature optimality"}


def count_recovery_coverage(k,**kwargs):return route_coverage(k,recoverable=True,**kwargs)


def exact_variant_coverage(k,**kwargs):return route_coverage(k,normalized=True,**kwargs)


def family_coverage(*,exact=False,data=None,routes=None):
    from .registry import registry,catalog
    data=registry() if data is None else data
    selected=data['frontier'].get('implemented_problem_ids',[r['id'] for r in catalog()[:data['frontier']['implemented_k']]])
    return route_coverage(len(selected),data=data,routes=routes,recoverable=not exact,normalized=exact,problem_ids=selected)


def candidate_paths(source,target,*,data=None,max_hops=4,limit=32,counting="bijective"):
    """Bounded simple-path discovery, never a claim of cheapest output size."""
    from .registry import registry
    if type(max_hops) is not int or max_hops<0 or type(limit) is not int or limit<1:
        raise ValueError("nonnegative hop cap and positive result limit required")
    data = registry() if data is None else data
    if counting not in ("bijective","recoverable","decision_only"): raise ValueError("unknown counting track")
    edges = [r for r in data["implementations"] if r.get("direct") and r.get("status")=="tested"
             and (certified_primitive(r) if counting=="bijective" else certified_recoverable(r) if counting=='recoverable' else r["counting"] in ("bijective","constant_factor","decision_only"))]
    adjacency = {}
    for edge in sorted(edges,key=lambda r:r["id"]):
        if edge["source"] != edge["target"]:
            adjacency.setdefault(edge["source"],[]).append(edge)
    from collections import deque
    stack = deque([(source,(),frozenset((source,)))])
    found,truncated = [],False
    while stack:
        node,path,visited = stack.popleft()
        if node==target:
            if len(found)==limit:
                truncated=True
                break
            found.append(list(path))
            continue
        if len(path)==max_hops: continue
        for edge in adjacency.get(node,[]):
            if edge["target"] not in visited:
                stack.append((edge["target"],path+(edge["id"],),visited | {edge["target"]}))
    return {"source":source,"target":target,"paths":sorted(found,key=lambda p:(len(p),p)),
            "max_hops":max_hops,"result_limit":limit,"truncated":truncated,
            "status":"discovery_only_not_automatic_efficiency_or_gate_admission"}
