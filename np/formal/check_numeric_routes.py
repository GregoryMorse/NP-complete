"""Compare typed compositions with registered Python routes."""

from copy import deepcopy
import json

from np.classic import BinaryILP
from np.families.numeric import Knapsack, Partition, SubsetSum
from np.formal.check_numeric_ilp import strict_equal
from np.formal.check_sat_subset_sum import bits, code
from np.model import CNF
from np.reductions import count_factor
from np.registry import registry
from np.routing import build_route, route_registry

from np.formal.generate_numeric_routes import PRIMITIVES, compile_routes


_NUMERIC_CASES = (
    SubsetSum((), 0, 1, 1), SubsetSum((), 1, 1, 1), SubsetSum((0, 1), 1, 1, 1),
)
_SAT_CASES = (CNF(0, ()), CNF(0, ((),)), CNF(2, ((1, -2),)))
SAMPLES = {
    'sat': _SAT_CASES, '3sat': _SAT_CASES, 'subset-sum': _NUMERIC_CASES,
    'knapsack': tuple(Knapsack(p.items, p.items, p.target, p.target,
                               p.item_bits, p.item_bits, p.target_bits, p.target_bits)
                      for p in _NUMERIC_CASES),
    'partition': (Partition((), 1), Partition((1,), 1), Partition((1, 1, 1, 1), 1)),
    'binary-ilp': (BinaryILP(0, (), (), 1, 1), BinaryILP(0, ((),), (-1,), 1, 1),
                   BinaryILP(2, ((1, 1),), (1,), 2, 2)),
}


def data(p):
    if isinstance(p, CNF):
        return dict(n=p.nvars, clauses=[list(c) for c in p.clauses])
    if isinstance(p, SubsetSum):
        return dict(items=list(p.items), target=p.target, bits=[p.item_bits, p.target_bits])
    if isinstance(p, Partition):
        return dict(items=list(p.items), bits=p.item_bits)
    if isinstance(p, Knapsack):
        return dict(weights=list(p.weights), profits=list(p.profits), capacity=p.capacity,
                    goal=p.goal, bits=[p.weight_bits,p.profit_bits,p.capacity_bits,p.goal_bits])
    if isinstance(p, BinaryILP):
        return dict(n=p.nvars, matrix=[list(row) for row in p.matrix], rhs=list(p.rhs),
                    bits=[p.coefficient_bits,p.rhs_bits])
    raise TypeError(type(p))


def rows(source, target, transform, inverse):
    n = source.parameters['witness_bits']
    result = []
    for u in range(2**n):
        w = bits(u, n)
        if source.accepts(w):
            image = transform(w)
            assert target.accepts(image) and inverse(image) == w
            result.append([u, code(image)])
        else:
            result.append([u])
    return result


def expected(route, source):
    built = build_route(route['id'], source)
    assert built.source == source and count_factor(built) == 1
    assert built.target.size == built.predicted_size
    forward = rows(source, built.target, built.encode, built.decode)
    complete = built.target.parameters['witness_bits'] <= 8
    reverse = rows(built.target, source, built.decode, built.encode) if complete else []
    if complete:
        assert {(u, v) for u, *rest in forward for v in rest} == {
            (u, v) for v, *rest in reverse for u in rest}
    return dict(route=route['id'], source=data(source), target=data(built.target),
                factors=[1]*len(route['steps']), source_rows=forward, target_rows=reverse)


def check_generation(root, audited):
    routes = route_registry()
    data = registry()
    module, runner, names = compile_routes(data, routes)
    assert (root/'NPFormal/Numeric/RegisteredNumericRoutes.lean').read_text(encoding='utf-8') == module
    assert (root/'NumericRouteFixtures.lean').read_text(encoding='utf-8') == runner
    assert all(f'NPFormal.RegisteredNumericRoutes.{n}{suffix}' in audited
               for n in names for suffix in ('', '_factor', '_witnesses'))
    return [r['id'] for r in routes['routes'] if set(r['steps']) <= PRIMITIVES.keys()]


def check(text):
    actual = json.loads(text)
    routes = [r for r in route_registry()['routes'] if set(r['steps']) <= PRIMITIVES.keys()]
    constructors = {step['id']:step for step in registry()['implementations']}
    assert all(constructors[i]['counting']=='bijective' for i in PRIMITIVES)
    profiles = [expected(route, source) for route in routes for source in SAMPLES[route['source']]]
    strict_equal(actual, profiles)
    control = deepcopy(actual[0])
    control['factors'][0] = 2
    try:
        strict_equal(control, profiles[0])
    except AssertionError:
        pass
    else:
        raise AssertionError('changed route divisor accepted')
    return dict(routes=len(routes), profiles=len(profiles),
                source_worlds=sum(len(r['source_rows']) for r in profiles),
                target_worlds=sum(len(r['target_rows']) for r in profiles),
                complete_profiles=sum(bool(r['target_rows']) for r in profiles),
                forward_pairs=sum(len(w)==2 for r in profiles for w in r['source_rows']),
                reverse_pairs=sum(len(w)==2 for r in profiles for w in r['target_rows']),
                rejected_corruptions=1)
