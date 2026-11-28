"""Check both Lean graph-map layouts against ordinary registered models."""

from itertools import combinations, permutations, product
import json
from pathlib import Path
from math import prod
from tempfile import TemporaryDirectory

from np.families.csp import FiniteCSP
from np.encodings.graph_anchors import anchor_regions
from np.families.graph_maps import GraphMapping, models
from np.formal.check_csp_routes import check_profiles, layout, samples, validate_generation
from np.formal.check_numeric_ilp import strict_equal
from np.formal.check_subset_cardinality import route_samples as subset_samples
from np.formal.generate_graph_map_routes import MAP_STEPS, MODES, compile_graph_map_routes, graph_map_routes
from np.formal.generate_subset_routes import KINDS
from np.graphs import Graph
from np.reductions import count_factor
from np.registry import build_reduction, registry
from np.research.finite_tables.check_hidden_tables import hidden_inputs
from np.routing import certified_recoverable, route_registry


def inputs():
    yield from hidden_inputs()
    yield FiniteCSP(((2, 17),), ())
    yield FiniteCSP(((2, 17),), (((0,), ((17,),)),))
    yield FiniteCSP(((2, 17), (6, 9)), (((0, 1), ((2, 9), (17, 6))),))


def fixture_file(path: Path):
    path.write_text(json.dumps([[p.domains, p.tables] for p in inputs()]), encoding="utf-8")
    return path


def candidate_sets(p):
    n = len(p.domains)
    active = [(scope, rows) for scope, rows in p.tables
              if len(rows) != prod(len(p.domains[v]) for v in scope)]
    chosen = sum(map(len, p.domains)) + sum(len(rows) for _, rows in active)
    return n + len(active), chosen, active


def expected_shape(p, exact, compact, factor):
    if any(not d for d in p.domains) or any(not rows for _, rows in p.tables):
        for q in (exact, compact):
            assert (q.pattern.nvertices, q.host.nvertices, len(q.pattern.edges), len(q.host.edges)) == (1, 0, 0, 0)
        assert factor == 1
        return
    order, labels, tables = candidate_sets(p)
    assert compact.pattern.nvertices == order and compact.host.nvertices == labels
    sizes = [len(d) for d in p.domains] + [len(rows) for _, rows in tables]
    replaced = sum(len(rows) * sum(len(p.domains[v])-1 for v in scope) for scope, rows in tables)
    assert len(compact.pattern.edges) == order * (order - 1) // 2
    assert len(compact.host.edges) == sum(a*b for a, b in combinations(sizes, 2)) - replaced
    if order <= 1:
        assert exact.pattern.nvertices == order and exact.host.nvertices == labels
        assert not exact.pattern.edges and not exact.host.edges
        return
    anchors, _ = anchor_regions(len(p.domains), len(tables))
    assert exact.pattern.nvertices == anchors + order
    assert exact.host.nvertices == anchors + labels
    assert len(exact.pattern.edges) == anchors - 1 + 2*order + sum(len(s) for s, _ in tables)
    assert len(exact.host.edges) == anchors - 1 + 2*labels + sum(len(s)*len(r) for s, r in tables)


def alphabetical_order(tag, selected):
    choices = list(selected)
    word = []
    while choices:
        remaining = 1
        for k in range(2, len(choices)):
            remaining *= k
        slot, tag = divmod(tag, remaining)
        word.append(choices.pop(slot))
    assert tag == 0
    return tuple(word)


def check(text):
    rows = [json.loads(line) for line in text.splitlines()]
    sources = list(inputs())
    assert len(rows) == len(sources)
    stats = dict(profiles=len(rows), registered_variants_checked=0, source_worlds=0,
                 exact_models=0, compact_checked_tags=0, native_complete_compact_profiles=0,
                 strict_smaller_vertex_profiles=0, positive_strict_profiles=0,
                 compact_more_host_edges=0, compact_no_larger_graph_counts=0)
    for p, row in zip(sources, rows):
        good = sorted(w for w in product(*p.domains) if p.accepts(w))
        stats["source_worlds"] += prod(map(len, p.domains))
        assert sorted(r[0] for r in row["models"]) == [list(w) for w in good]
        stats["exact_models"] += len(good)
        stats["compact_checked_tags"] += sum(len(profile[-1]) for profile in row["models"])
        compact_complete = row["factor"] <= 120
        stats["native_complete_compact_profiles"] += compact_complete
        stats["strict_smaller_vertex_profiles"] += (
            row["factor"] > 1
            and row["compact"]["pattern"][0] + row["compact"]["host"][0]
            < row["exact"]["pattern"][0] + row["exact"]["host"][0])
        if row["factor"] > 1:
            stats["positive_strict_profiles"] += bool(good)
            stats["compact_more_host_edges"] += len(row["compact"]["host"][1]) > len(row["exact"]["host"][1])
            stats["compact_no_larger_graph_counts"] += all(
                (c[0] <= e[0] and len(c[1]) <= len(e[1]))
                for c, e in ((row["compact"][key], row["exact"][key]) for key in ("pattern", "host")))
        for kind in ("finite-csp", "binary-csp"):
            if kind == "binary-csp" and any(len(scope) > 2 for scope, _ in p.tables):
                continue
            source = FiniteCSP(p.domains, p.tables, kind)
            for target_id in MODES:
                exact = build_reduction(f"GM05E-{kind}-{target_id}", source)
                compact = build_reduction(f"GM05F-{kind}-{target_id}", source)
                assert exact.target.size == exact.predicted_size
                assert compact.target.size == compact.predicted_size
                assert count_factor(exact) == 1 and count_factor(compact) == row["factor"]
                expected_shape(source, exact.target, compact.target, row["factor"])
                strict_equal(row["exact"], layout(exact.target))
                strict_equal(row["compact"], layout(compact.target))
                assert set(models(exact.target)) == {exact.encode(w) for w in good}
                if compact_complete:
                    assert set(models(compact.target)) == {
                        label_map for w in good for label_map in permutations(compact.encode(w))}
                for w, exact_image, back, replay, tagged in row["models"]:
                    w = tuple(w)
                    image = tuple(exact_image)
                    assert exact.encode(w) == image and exact.decode(image) == w
                    assert tuple(back) == w and replay == exact_image
                    canonical = compact.encode(w)
                    factor = row["factor"]
                    assert [r[0] for r in tagged] == (list(range(factor)) if compact_complete
                                                     else [0, factor//2, factor-1])
                    for tag, target, decoded, checked_tag, inverse in tagged:
                        image = tuple(target)
                        assert image == alphabetical_order(tag, canonical)
                        assert compact.decode(image) == w and compact.target.accepts(image)
                        assert tuple(decoded) == w and checked_tag == tag and inverse == target
                stats["registered_variants_checked"] += 2
    return stats


def positions(n, directed):
    return tuple(permutations(range(n), 2) if directed else combinations(range(n), 2))


def map_instance(mode, directed, n, pattern_mask, h, host_mask):
    def graph(order, mask):
        return Graph(order, tuple(edge for i, edge in enumerate(positions(order, directed))
                                  if mask & (1 << i)), directed)
    return GraphMapping(graph(n, pattern_mask), graph(h, host_mask), mode)


def mapping_samples(mode):
    for args in ((False, 0, 0, 0, 0), (False, 1, 0, 0, 0), (False, 1, 0, 2, 0), (False, 2, 0, 2, 1),
                 (False, 2, 1, 3, 3), (True, 2, 1, 2, 2), (True, 2, 3, 2, 1), (True, 3, 1, 2, 3)):
        yield map_instance(mode, *args)


def mapping_boundaries(mode):
    for directed, n, h in product((False, True), range(3), range(3)):
        for a, b in product(range(2**len(positions(n, directed))), range(2**len(positions(h, directed)))):
            yield map_instance(mode, directed, n, a, h, b)
    yield from mapping_samples(mode)


def route_samples(problem):
    if problem in MODES:
        return mapping_samples(problem)
    if problem in KINDS:
        return subset_samples(problem)
    return samples(problem)


def check_reverse(output):
    direct = [dict(id=f"GM06-{mode}", source=mode, steps=[f"GM06-{mode}"]) for mode in MODES]
    stats = check_profiles(output, direct, mapping_boundaries, build=build_reduction)
    stats["primitives"] = stats.pop("routes")
    return stats


def check_routes(output):
    return check_profiles(output, graph_map_routes(route_registry()), route_samples)


def check_generation(root, audited):
    return validate_generation(root, audited, compile_graph_map_routes, 'GraphMap/RegisteredGraphMapRoutes.lean',
                               'GraphMapRouteFixtures.lean', 'RegisteredGraphMapRoutes')


def check_factorial_adapters(audited):
    entries = {row["id"]: row for row in registry()["implementations"]}
    adapters = {}
    for source, name in (("finite-csp", "factorialFinite"), ("binary-csp", "factorialBinary")):
        for target in MODES:
            identifier = f"GM05F-{source}-{target}"
            row = entries[identifier]
            theorem = f"NPFormal.GraphMapData.{name}"
            assert theorem in audited, theorem
            assert certified_recoverable(row)
            assert row["count_factor_kind"] == "factorial_clique_order"
            assert (row["source"], row["target"], row["function"], row["options"]) == (
                source, target, "csp_to_compact_map", {"source_id": source, "target_id": target})
            adapters[identifier] = theorem
    return adapters


def replay_graph_maps(root, run, audited):
    """Check the registered exact, factorial, reverse and composed maps."""
    from np.formal.check_compact_graph_edges import check as check_edges
    from np.formal.check_graph_map_cnf import REPLAYS, check as check_cnf, check_adapters
    from np.formal.check_ordered_graph_maps import check_output, write_cases

    route_ids = check_generation(root, audited)
    factorial = check_factorial_adapters(audited)
    cnf_adapters = check_adapters(MODES, audited)
    with TemporaryDirectory(prefix="graph-map-replay-", dir=root.parent / "tmp") as scratch:
        direct_path = fixture_file(Path(scratch) / "direct.json")
        incoming = check(run("env", "lean", "--run", "CSPGraphMapFixtures.lean", str(direct_path), timeout=300))
        ordered_path = Path(scratch) / "ordered.json"
        write_cases(ordered_path)
        ordered = check_output(run(
            "env", "lean", "--run", "OrderedGraphMapFixtures.lean", str(ordered_path), timeout=300))
        factorial_sizes = check_edges(run(
            "env", "lean", "--run", "CompactEdgeFixtures.lean", str(ordered_path), timeout=300))
    reverse = check_reverse(run("env", "lean", "--run", "GraphMapTableFixtures.lean", timeout=180))
    routes = check_routes(run("env", "lean", "--run", "GraphMapRouteFixtures.lean", timeout=720))
    cnf_replays = {
        key: check_cnf(run("env", "lean", "--run", fixture, timeout=210),
                       MODES, mapping_boundaries, map_instance, variants, cases)
        for fixture, key, variants, cases in REPLAYS
    }
    return dict(graph_map_routes_proved=route_ids, graph_map_routes_cross_language=routes,
                graph_map_typed_primitives=list(MAP_STEPS), graph_map_factorial_primitives=factorial,
                graph_map_incoming_cross_language=incoming, graph_map_reverse_cross_language=reverse,
                graph_map_ordered_cross_language=ordered, graph_map_factorial_sizes_cross_language=factorial_sizes,
                graph_map_cnf_primitives=cnf_adapters, **cnf_replays)
