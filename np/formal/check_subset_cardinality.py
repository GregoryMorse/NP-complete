"""Cross-check the staged V02 proof against the registered Python compiler."""

from itertools import combinations
import json
from pathlib import Path

from np.classic import VertexSubset
from np.formal.check_csp_routes import check_profiles, validate_generation
from np.formal.check_numeric_ilp import strict_equal
from np.formal.check_numeric_routes import data
from np.formal.check_sat_subset_sum import bits, code
from np.formal.generate_subset_routes import compile_subset_routes, subset_routes
from np.graphs import Graph
from np.reductions import count_factor
from np.registry import build_reduction
from np.routing import route_registry
from np.solvers import models


KINDS = ("independent-set", "vertex-cover", "clique")


def cases():
    for n in range(5):
        for mask in range(2 ** (n * (n - 1) // 2)):
            for bound in range(-1, n + 2):
                yield [n, mask, bound]
    for n, mask in ((0, 0), (4, 19)):
        for bound in (-(2 ** 128), 2 ** 128):
            yield [n, mask, bound]


def graph_from_mask(n, mask):
    return Graph(n, tuple(e for i, e in enumerate(combinations(range(n), 2)) if mask & (1 << i)), False)


def sources():
    for n, mask, bound in cases():
        graph = graph_from_mask(n, mask)
        for kind in KINDS:
            yield VertexSubset(graph, bound, kind)


def vector(p):
    n = p.graph.nvertices
    cap = p.threshold if p.kind == "vertex-cover" else n - p.threshold
    if cap < 0:
        return 0, 1, 0, 0
    conflicts = len(p.graph.edges)
    if p.kind == "clique":
        conflicts = n * (n - 1) // 2 - conflicts
    if cap == 0:
        return 0, int(conflicts > 0), 0, 0
    if cap >= n:
        return n, conflicts, 2 * conflicts, 2 if conflicts else 0
    d = n.bit_length()
    z = d - cap.bit_count()
    return (n + 1 + 3 * d * n + d - 1,
            1 + conflicts + 10 * d * n + 3 * (d - 1) + z,
            1 + 2 * conflicts + 30 * d * n + 7 * (d - 1) + 2 * z, 3)


def check(output):
    stats = dict(profiles=0, tested_variants=0, source_worlds=0, target_worlds=0,
                 forward_pairs=0, reverse_pairs=0, complete_profiles=0,
                 smaller_positive=0, smaller_negative=0)
    observed = [json.loads(line) for line in output.splitlines()]
    expected = []
    for p in sources():
        n = p.graph.nvertices
        sat = build_reduction(f"V02-{p.kind}-sat", p)
        narrow = build_reduction(f"V02-{p.kind}-3sat", p)
        q = sat.target
        assert q.nvars == narrow.target.nvars and q.clauses == narrow.target.clauses
        assert q.size == sat.predicted_size == narrow.predicted_size
        assert count_factor(sat) == count_factor(narrow) == 1 and narrow.target.is_3cnf
        assert tuple(q.parameters[k] for k in ("n", "m", "L", "k")) == vector(p)
        forward = []
        for u in range(2 ** n):
            w = bits(u, n)
            if p.accepts(w):
                v = sat.encode(w)
                assert q.accepts(v) and sat.decode(v) == w
                assert narrow.encode(w) == v and narrow.decode(v) == w
                forward.append([u, code(v), u])
        reverse = []
        for v in models(q):
            u = sat.decode(v)
            assert p.accepts(u) and sat.encode(u) == v
            assert narrow.encode(u) == v and narrow.decode(v) == u
            reverse.append([code(v), code(u), code(v)])
        reverse.sort()
        assert reverse == sorted([v, u, v] for u, v, _ in forward)
        complete = q.nvars <= 12
        target_worlds = 2 ** q.nvars if complete else 0
        if complete:
            assert [encoded for encoded, _, _ in reverse] == [
                u for u in range(target_worlds) if q.accepts(bits(u, q.nvars))]
        if n > 0 and (p.threshold == 0 if p.kind == "vertex-cover" else p.threshold == n):
            assert q.nvars == 0 and len(forward) <= 1
            stats["smaller_positive" if forward else "smaller_negative"] += 1
        expected.append(dict(compiler=data(q), forward=forward, reverse=reverse if complete else [],
                             target_worlds=target_worlds, complete=complete))
        stats["profiles"] += 1
        stats["tested_variants"] += 2
        stats["source_worlds"] += 2 ** n
        stats["target_worlds"] += target_worlds
        stats["forward_pairs"] += len(forward)
        stats["reverse_pairs"] += len(reverse) if complete else 0
        stats["complete_profiles"] += complete
    strict_equal(observed, expected)
    return stats


def fixture_file(path: Path):
    path.write_text(json.dumps([[n, [mask, bound]] for n, mask, bound in cases()]), encoding="utf-8")
    return path


def route_samples(kind):
    assert kind in KINDS
    for n, mask, cap in ((0, 0, 0), (0, 0, -1), (2, 1, 0), (2, 0, 0), (2, 1, 1), (2, 0, 2)):
        yield VertexSubset(graph_from_mask(n, mask), cap if kind == "vertex-cover" else n-cap, kind)


def check_routes(text):
    return check_profiles(text, subset_routes(route_registry()), route_samples)


def check_generation(root, audited):
    return validate_generation(root, audited, compile_subset_routes, 'GraphSubset/RegisteredSubsetRoutes.lean',
                               'SubsetRouteFixtures.lean', 'RegisteredSubsetRoutes')
