"""Replay both witness maps of the registry's typed table routes."""

from copy import deepcopy
from itertools import product
import json
from math import prod

from np.classic import ExactCover, VertexSubset
from np.families.csp import FiniteCSP
from np.families.graph_maps import GraphMapping
from np.families.set_matching import SetPacking
from np.formal.check_graph_routes import cases
from np.formal.check_numeric_ilp import strict_equal
from np.formal.check_numeric_routes import SAMPLES, data
from np.formal.check_sat_subset_sum import bits, code
from np.formal.generate_csp_routes import compile_csp_routes, csp_routes
from np.graphs import Graph, brute_cycles
from np.reductions import count_factor
from np.registry import registry
from np.routing import build_route, route_registry


def check_generation(root, audited):
    return validate_generation(root, audited, compile_csp_routes, 'CSP/RegisteredCSPRoutes.lean',
                               'CSPRouteFixtures.lean', 'RegisteredCSPRoutes')


def validate_generation(root, audited, generate, module_path, fixture_path, namespace):
    module, runner, names, identifiers = generate(registry(), route_registry())
    assert (root/'NPFormal'/module_path).read_text(encoding='utf-8') == module
    assert (root/fixture_path).read_text(encoding='utf-8') == runner
    assert all(f'NPFormal.{namespace}.{name}{suffix}' in audited
               for name in names for suffix in ('', '_factor', '_witnesses'))
    return identifiers


TABLE_SAMPLES = (
    ((), ()), ((), (((), ()),)), (((4, 9),), ()),
    (((5, 20),), (((0,), ((20,),)),)), (((),), ()),
)


def samples(problem):
    if problem in SAMPLES:
        return SAMPLES[problem]
    if problem in ('finite-csp', 'binary-csp'):
        return [FiniteCSP(domains, tables, problem) for domains, tables in TABLE_SAMPLES]
    assert problem in ('directed-hamiltonian-cycle', 'undirected-hamiltonian-cycle')
    return [g for g, _ in cases(problem == 'directed-hamiltonian-cycle')]


def layout(p):
    if isinstance(p, FiniteCSP):
        return dict(domains=[list(d) for d in p.domains],
                    tables=[[list(scope), list(map(list, rows))] for scope, rows in p.tables])
    if isinstance(p, Graph):
        return dict(n=p.nvertices, directed=p.directed, edges=[list(e) for e in p.edges])
    if isinstance(p, VertexSubset):
        return dict(n=p.graph.nvertices, bound=p.threshold, edges=[list(e) for e in p.graph.edges])
    if isinstance(p, SetPacking):
        return dict(universe=p.universe, bound=p.threshold, sets=[list(s) for s in p.sets])
    if isinstance(p, ExactCover):
        return dict(universe=p.universe, sets=[list(s) for s in p.sets])
    if isinstance(p, GraphMapping):
        return dict(directed=p.pattern.directed,
                    pattern=[p.pattern.nvertices, [list(e) for e in p.pattern.edges]],
                    host=[p.host.nvertices, [list(e) for e in p.host.edges]])
    return data(p)


def world_count(p):
    if isinstance(p, FiniteCSP):
        return prod(map(len, p.domains))
    if isinstance(p, Graph):
        return p.nvertices**p.nvertices
    if isinstance(p, GraphMapping):
        return p.host.nvertices**p.pattern.nvertices
    return 2**p.parameters['witness_bits']


def accepted(p):
    if isinstance(p, FiniteCSP):
        return (w for w in product(*p.domains) if p.accepts(w))
    if isinstance(p, Graph):
        n = p.nvertices
        return sorted(brute_cycles(p), key=lambda w: sum(v*n**i for i, v in enumerate(w)))
    if isinstance(p, GraphMapping):
        return (w for w in product(range(p.host.nvertices), repeat=p.pattern.nvertices) if p.accepts(w))
    n = p.parameters['witness_bits']
    return (w for u in range(2**n) if p.accepts(w := bits(u, n)))


def render(p, w):
    return list(w) if isinstance(p, (FiniteCSP, Graph, GraphMapping)) else code(w)


def expected(record, source, build=build_route):
    built = build(record['id'], source)
    target = built.target
    assert built.source == source and target.size == built.predicted_size and count_factor(built) == 1
    forward = []
    images = set()
    for w in accepted(source):
        lifted = built.encode(w)
        back = built.decode(lifted)
        assert target.accepts(lifted) and back == w
        assert lifted not in images
        images.add(lifted)
        forward.append([render(source, w), render(target, lifted), render(source, back)])
    target_worlds = world_count(target)
    complete = target_worlds <= 256
    reverse = []
    if complete:
        for w in accepted(target):
            original = built.decode(w)
            restored = built.encode(original)
            assert source.accepts(original) and restored == w
            reverse.append([render(target, w), render(source, original), render(target, restored)])
        assert sorted([t, s, t] for s, t, _ in forward) == sorted(reverse)
    return dict(route=record['id'], source=layout(source), target=layout(target),
                factors=[1]*len(record['steps']), source_worlds=world_count(source),
                target_worlds=target_worlds if complete else 0, complete=complete,
                forward=forward, reverse=sorted(reverse))


def normalize(profile):
    profile['forward'] = sorted(profile['forward'])
    profile['reverse'] = sorted(profile['reverse'])
    return profile


def check(text):
    return check_profiles(text, csp_routes(route_registry()), samples)


def check_profiles(text, routes, source_samples, *, build=build_route):
    observed = [normalize(json.loads(line)) for line in text.splitlines()]
    expected_rows = [normalize(expected(row, p, build)) for row in routes for p in source_samples(row['source'])]
    strict_equal(observed, expected_rows)
    selected = next(i for i, p in enumerate(observed) if p['forward']
                    and any(isinstance(row[1], int) or row[1] for row in p['forward']))
    bad_label, bad_factor = deepcopy(observed[selected]), deepcopy(observed[selected])
    altered = next(row for row in bad_label['forward'] if isinstance(row[1], int) or row[1])
    if isinstance(altered[1], int):
        altered[1] += 1
    else:
        altered[1][0] += 1
    bad_factor['factors'][-1] = 2
    for forged in (bad_label, bad_factor):
        try:
            strict_equal(forged, expected_rows[selected])
        except AssertionError:
            pass
        else:
            raise AssertionError('corrupted table route evidence accepted')
    return dict(routes=len(routes), profiles=len(observed),
                source_worlds=sum(p['source_worlds'] for p in observed),
                target_worlds=sum(p['target_worlds'] for p in observed),
                complete_profiles=sum(p['complete'] for p in observed),
                forward_pairs=sum(len(p['forward']) for p in observed),
                reverse_pairs=sum(len(p['reverse']) for p in observed), rejected_corruptions=2)
