"""Independently check the compact graph edge census and raw parameter vector."""

from itertools import combinations
import json
from math import prod

from np.families.csp import FiniteCSP
from np.families.graph_maps import KINDS
from np.formal.check_numeric_ilp import strict_equal
from np.formal.check_ordered_graph_maps import examples
from np.registry import build_reduction


def expected(p):
    tables = [(scope, rows) for scope, rows in p.tables
              if len(rows) != prod(len(p.domains[v]) for v in scope)]
    sizes = [len(values) for values in p.domains] + [len(rows) for _, rows in tables]
    cross = sum(a * b for a, b in combinations(sizes, 2))
    possible = sum(sum(len(p.domains[v]) for v in scope) * len(rows) for scope, rows in tables)
    compatible = sum(len(scope) * len(rows) for scope, rows in tables)
    bad = any(not d for d in p.domains) or any(not rows for _, rows in p.tables)
    fields = [1, 0, 0, 0] if bad else [len(sizes), len(sizes)*(len(sizes)-1)//2,
                                       sum(sizes), cross - possible + compatible]
    outputs = {"finite": [], "binary": []}
    for family in outputs:
        if family == "binary" and any(len(scope) > 2 for scope, _ in p.tables):
            continue
        source_id = f"{family}-csp"
        source = FiniteCSP(p.domains, p.tables, source_id)
        for kind in KINDS:
            result = build_reduction(f"GM05F-{source_id}-{kind}", source)
            graph = result.target
            raw = [graph.parameters[key] for key in ("n_G", "m_G", "n_H", "m_H")]
            assert raw == fields and graph.size == result.predicted_size
            outputs[family].append(fields)
    return dict(bad=bad, **outputs, sizesByBlock=sizes, weightedPairs=cross,
                incidenceSlots=possible, compatibleIncidences=compatible,
                removed=possible - compatible)


def check(output):
    observed = [json.loads(line) for line in output.splitlines()]
    wanted = [expected(p) for p in examples()]
    strict_equal(observed, wanted)
    return dict(profiles=len(wanted), adapters=sum(len(r["finite"])+len(r["binary"]) for r in wanted),
                false_profiles=sum(row["bad"] for row in wanted),
                positive_removed_profiles=sum(row["removed"]>0 and not row["bad"] for row in wanted),
                generic_host_edges=sum(row["finite"][0][3] for row in wanted))
