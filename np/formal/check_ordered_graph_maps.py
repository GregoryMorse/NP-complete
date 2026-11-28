"""Compare the checked shared-anchor compiler against independent model and size checks."""

import json
from itertools import combinations, product
from math import prod

from np.families.csp import FiniteCSP
from np.families.graph_maps import KINDS, models
from np.formal.check_csp_graph_maps import inputs
from np.formal.check_csp_routes import layout
from np.formal.check_numeric_ilp import strict_equal
from np.research.graph_mapping_attachments import change_anchors, indexed_reference
from np.registry import build_reduction


def examples():
    worlds = tuple(product((0, 1), repeat=3))
    ternary = (
        FiniteCSP(((0, 1),) * 3, (((0, 1, 2), tuple(
            row for i, row in enumerate(worlds) if mask & (1 << i))),))
        for mask in range(256)
    )
    scopes = tuple(combinations(range(4), 2))
    compound = (
        FiniteCSP(((1, 9),) * 4, tuple(
            (scope, ((1, 1), (9, 9)) if flag else ((1, 9), (9, 1)))
            for scope, flag in zip(scopes, flags, strict=True)))
        for flags in product((False, True), repeat=len(scopes))
    )
    return list(dict.fromkeys(p for group in (inputs(), ternary, compound) for p in group))


def write_cases(path):
    path.write_text(json.dumps([(p.domains, p.tables) for p in examples()]), encoding="utf-8")


def check_output(text):
    rows = list(map(json.loads, text.splitlines()))
    sources = examples()
    assert len(rows) == len(sources)
    stats = dict(profiles=len(sources), adapters=0, source_worlds=0, exact_pairs=0,
                 small_lean_worlds=0, strict_size_profiles=0, zero_model_adapters=0)
    for p, observed in zip(sources, rows, strict=True):
        good = list(w for w in product(*p.domains) if p.accepts(w))
        check_binary = all(len(scope) <= 2 for scope, _ in p.tables)
        expected_by_kind = {"finite": [], "binary": []}
        for mode in KINDS:
            reference, encode_reference = indexed_reference(p, mode)
            q, new, old = change_anchors(p, reference)
            models_by_source = {
                w: tuple(range(new)) + tuple(label + new - old for label in encode_reference(w)[old:])
                for w in good
            }
            assert len(set(models_by_source.values())) == len(good)
            assert set(models(q)) == set(models_by_source.values())
            for before, after in ((reference.pattern, q.pattern), (reference.host, q.host)):
                assert before.nvertices - after.nvertices == len(before.edges) - len(after.edges) == old - new
            capacity = q.host.nvertices**q.pattern.nvertices
            forward = [[list(w), list(v), list(w), list(v), True] for w, v in models_by_source.items()]
            reverse = [[list(v), list(w), list(v)] for w, v in models_by_source.items()] if capacity <= 256 else []
            row = dict(target=layout(q), complete=capacity <= 256, forward=sorted(forward),
                       reverse=sorted(reverse))
            expected_by_kind["finite"].append(row)
            if check_binary:
                expected_by_kind["binary"].append(row)
            for source_kind in ("finite", "binary") if check_binary else ("finite",):
                source_id = f"{source_kind}-csp"
                source = FiniteCSP(p.domains, p.tables, source_id)
                built = build_reduction(f"GM05E-{source_id}-{mode}", source)
                assert built.target == q and built.target.size == built.predicted_size
                assert all(built.encode(w) == v and built.decode(v) == w for w, v in models_by_source.items())
            variants = 1 + check_binary
            stats["adapters"] += variants
            stats["source_worlds"] += prod(map(len, p.domains)) * variants
            stats["small_lean_worlds"] += (capacity if capacity <= 256 else 0) * variants
            stats["exact_pairs"] += len(good) * variants
            stats["strict_size_profiles"] += (new < old) * variants
            stats["zero_model_adapters"] += (not good) * variants
        for group in observed.values():
            for record in group:
                record["forward"].sort()
                record["reverse"].sort()
        strict_equal(observed, expected_by_kind)
    return stats
