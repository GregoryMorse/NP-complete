"""Compare exact and tagged graph compositions with the Python registry."""

from copy import deepcopy
import json
from math import prod

from np.formal.check_numeric_ilp import strict_equal
from np.formal.check_numeric_routes import data
from np.formal.check_path_cycles import pairs
from np.formal.check_sat_subset_sum import bits, code
from np.formal.generate_graph_routes import compile_graph_routes, graph_routes
from np.graphs import Graph, brute_cycles
from np.reductions import count_factor, decode_with_tag, encode_with_tag
from np.registry import build_reduction, registry
from np.routing import build_path, build_route, route_registry


TRAVERSAL = (
    ('H01D-dhc-3sat', True, False),
    ('H01D-uhc-3sat', False, True),
    ('H01U-uhc-3sat', False, False),
)


def check_generation(root, audited):
    module, runner, names, identifiers = compile_graph_routes(registry(), route_registry())
    assert (root/'NPFormal/Hamiltonian/RegisteredGraphRoutes.lean').read_text(encoding='utf-8') == module
    assert (root/'GraphRouteFixtures.lean').read_text(encoding='utf-8') == runner
    assert all(f'NPFormal.RegisteredGraphRoutes.{name}{suffix}' in audited
               for name in names for suffix in ('', '_factor', '_witnesses'))
    return identifiers


def cases(directed):
    complete = lambda n: 2**len(pairs(n, directed)) - 1
    profiles = [(0, 0), (1, 0), (2, 0), (2, complete(2)), (3, 0), (3, complete(3))]
    for n, mask in profiles:
        edges = tuple(e for i, e in enumerate(pairs(n, directed)) if mask & (1 << i))
        yield Graph(n, edges, directed), mask


def profile(identifier, source, mask, reduction, factors):
    assert reduction.source == source and reduction.target.size == reduction.predicted_size
    assert count_factor(reduction) == prod(factors)
    target = reduction.target
    n = source.nvertices
    forward = []
    for witness in sorted(brute_cycles(source), key=lambda w: sum(v*n**i for i, v in enumerate(w))):
        for tag in range(count_factor(reduction)):
            out = encode_with_tag(reduction, witness, tag)
            assert target.accepts(out)
            back, back_tag = decode_with_tag(reduction, out)
            assert (back, back_tag) == (witness, tag)
            forward.append([list(witness), tag, code(out), list(back), back_tag])
    assert len({row[2] for row in forward}) == len(forward)
    width = target.parameters['witness_bits']
    reverse = []
    if width <= 8:
        for u in range(2**width):
            w = bits(u, width)
            if target.accepts(w):
                found, tag = decode_with_tag(reduction, w)
                assert source.accepts(found) and encode_with_tag(reduction, found, tag) == w
                reverse.append([u, list(found), tag])
            else:
                reverse.append([u])
        assert sorted([u, w, tag] for w, tag, u, _, _ in forward) == [r for r in reverse if len(r) == 3]
    return dict(route=identifier, n=n, directed=source.directed, mask=mask, target=data(target),
                factors=factors, source=forward, target_rows=reverse)


def traversal_steps():
    declarations = {r['id']:r for r in registry()['implementations']}
    steps = []
    for identifier, directed, root in TRAVERSAL:
        record = declarations[identifier]
        mode = ('directed' if directed else 'undirected') + '-hamiltonian-cycle'
        assert (record['source'], record['target'], record['function'], record['counting']) == (
            mode, '3sat', 'cycle_to_cnf', 'constant_factor')
        assert record['options'] == dict(width_three=True, root=root, canonical_orientation=False)
        steps.append((identifier, directed, root, mode))
    return steps


def check(output):
    actual = [json.loads(line) for line in output.splitlines()]
    expected = []
    routes = graph_routes(route_registry())
    for record in routes:
        directed = record['source'] == 'directed-hamiltonian-cycle'
        for g, mask in cases(directed):
            expected.append(profile(record['id'], g, mask, build_route(record['id'], g),
                                    [1]*len(record['steps'])))
    traversal = traversal_steps()
    for identifier, directed, root, mode in traversal:
        for g, mask in cases(directed):
            first = build_reduction(identifier, g)
            order = g.nvertices
            factor = (1 if order < (2 if directed else 3) else
                      (1 if root else order) * (1 if directed else 2))
            assert count_factor(first) == factor
            expected.append(profile(identifier, g, mask, build_path(mode, [identifier, 'K25-sum-3sat'], g),
                                    [factor, 1]))
    strict_equal(actual, expected)
    positive = next(i for i, row in enumerate(expected) if row['source'] and prod(row['factors']) > 1)
    bad_factor, bad_codec = deepcopy(actual[positive]), deepcopy(actual[positive])
    bad_factor['factors'][0] += 1
    bad_codec['source'][0][-1] += 1
    for forged in (bad_factor, bad_codec):
        try:
            strict_equal(forged, expected[positive])
        except AssertionError:
            pass
        else:
            raise AssertionError('corrupted graph route evidence accepted')
    return dict(routes=len(routes), composed_traversal_paths=len(traversal), profiles=len(expected),
                source_worlds=sum(row['n']**row['n'] for row in expected),
                target_worlds=sum(len(row['target_rows']) for row in expected),
                complete_profiles=sum(bool(row['target_rows']) for row in expected),
                forward_pairs=sum(len(row['source']) for row in expected),
                strict_profiles=sum(bool(row['source']) and prod(row['factors']) > 1 for row in expected),
                rejected_corruptions=2)
