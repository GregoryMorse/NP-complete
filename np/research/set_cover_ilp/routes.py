"""Generate registered routes through the bounded-set incidence adapters."""

from np.formal.generate_cover_routes import NODES as BASE_NODES, PRIMITIVES as BASE_STEPS, probe_view
from np.formal.generate_typed_routes import compile_exact


DOMAINS = ('set-cover', 'hitting-set')
VIEWS = {'set-cover': 'coverView', 'hitting-set': 'hittingView'}
STEPS = {
    'SC01-set-cover': ('set-cover', 'hitting-set', 'set_duality', {}, 'coverToHitting'),
    'SC01-hitting-set': ('hitting-set', 'set-cover', 'set_duality', {}, 'hittingToCover'),
    'SC02-set-cover': ('set-cover', 'binary-ilp', 'set_to_ilp',
                       {'compact': True}, 'GuardedCoverage.coverILP'),
    'SC02-hitting-set': ('hitting-set', 'binary-ilp', 'set_to_ilp',
                         {'compact': True}, 'GuardedCoverage.hittingILP'),
    'SC03-set-cover': ('vertex-cover', 'set-cover', 'vertex_cover_to_set',
                       {'target_id': 'set-cover'}, 'SetCoverILP.graphToCover'),
    'SC03-hitting-set': ('vertex-cover', 'hitting-set', 'vertex_cover_to_set',
                         {'target_id': 'hitting-set'}, 'SetCoverILP.graphToHitting'),
}
NODES = BASE_NODES | {'set-cover': 'coverProblem', 'hitting-set': 'hittingProblem'}
PRIMITIVES = BASE_STEPS | STEPS
NAMESPACE = 'RegisteredSetCoverRoutes'
PRIMARY = ('SetCoverILP', 'MinimalCoverage', 'GuardedCoverage')
IMPORTS = ('GuardedCoverage', 'NPFormal.ExactCover.RegisteredExactCoverRoutes')
PROBE_IMPORTS = ('SetCoverProbes', 'NPFormal.Testing.SetPackingProbes',
                 'NPFormal.Testing.ExactCoverRouteProbes')
PRIMITIVE_THEOREMS = ('NPFormal.coverToHitting', 'NPFormal.hittingToCover',
                      *(f'NPFormal.{entry[-1]}' for entry in tuple(STEPS.values())[2:]))


def selected(routes):
    return [r for r in routes['routes']
            if set(r['steps']) & STEPS.keys() and set(r['steps']) <= PRIMITIVES.keys()]


def view(problem, source):
    if problem in VIEWS:
        return f'(SetCoverProbes.{VIEWS[problem]} SetCoverProbes.regular)'
    return probe_view(problem, source)


def generate(data, catalogue):
    rows = selected(catalogue)
    module, runner, declarations, ids = compile_exact(
        data, rows, NODES, PRIMITIVES, namespace=NAMESPACE, location=NAMESPACE,
        imports=IMPORTS, views=view, fixture_imports=PROBE_IMPORTS)
    direct = []
    for identifier, (source, target, _, _, proof) in STEPS.items():
        source_view = (f'(SetCoverProbes.{VIEWS[source]} SetCoverProbes.boundaries)'
                       if source in VIEWS else view(source, True))
        direct.append(f'  SetCoverProbes.primitive "{identifier}" ({proof}) {source_view} {view(target, False)}')
    runner = runner.replace(f'import NPFormal.{NAMESPACE}', f'import {NAMESPACE}', 1)
    return module, runner + '\n'.join(direct) + '\n', declarations, ids
