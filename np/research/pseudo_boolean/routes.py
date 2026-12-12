"""Use the four signed constraint adapters in existing exact route programs."""

from np.formal.generate_typed_routes import compile_exact
from np.research.dominating_set.routes import IMPORTS as DOM_IMPORTS, view as domain_view
from np.research.graph_deletion.typed_routes import TARGETS
from np.research.set_cover_ilp.deletion_routes import NODES as BASE_NODES, PRIMITIVES as BASE_STEPS


NAMESPACE = 'RegisteredPseudoBoolean'
IMPORTS = (*DOM_IMPORTS, 'ClausalPseudoBoolean', 'DeletionSatSource')
PROBE_IMPORTS = ('PseudoBooleanProbes', 'DeletionSatDecision', 'NPFormal.Testing.SetPackingProbes')
PSEUDO_BOOLEAN = 'pseudo-boolean-sat'
STEPS = {
    'C01-sat': ('sat', PSEUDO_BOOLEAN, 'sat_to_pb', {'source_id': 'sat'}, 'ClausalPseudoBoolean.sat'),
    'C01-3sat': ('3sat', PSEUDO_BOOLEAN, 'sat_to_pb', {'source_id': '3sat'}, 'ClausalPseudoBoolean.three'),
    'C02': (PSEUDO_BOOLEAN, 'binary-ilp', 'pb_to_ilp', {}, 'PseudoBooleanBridge.toILP'),
    'C03': ('binary-ilp', PSEUDO_BOOLEAN, 'ilp_to_pb', {}, 'PseudoBooleanBridge.fromILP'),
}
NODES = BASE_NODES | {PSEUDO_BOOLEAN: 'PseudoBooleanBridge.problem'}
PRIMITIVES = BASE_STEPS | STEPS
DIRECT_SOURCES = {
    'sat': 'DominationProbes.directSAT',
    '3sat': 'DominationProbes.directThree',
    'binary-ilp': 'PseudoBooleanProbes.directILP',
    PSEUDO_BOOLEAN: '(PseudoBooleanProbes.pbView PseudoBooleanProbes.directCases)',
}


def selected(catalogue):
    return [route for route in catalogue['routes']
            if STEPS.keys() & set(route['steps']) and set(route['steps']) <= PRIMITIVES.keys()]


def view(problem, source):
    if problem == PSEUDO_BOOLEAN:
        return '(PseudoBooleanProbes.pbView)'
    if problem in TARGETS:
        assert not source
        return {
            'feedback-vertex-set': '(fanView .forest)',
            'odd-cycle-transversal': '(fanView .oddCycle)',
            'directed-feedback-arc-set': '(portView)',
        }[problem]
    return domain_view(problem, source)


def generate(data, catalogue):
    routes = selected(catalogue)
    sources = {r['source'] for r in routes}
    setup = tuple(f'  let {stem} ← IO.ofExcept {stem}Samples' for stem in ('finite','binary')
                  if f'{stem}-csp' in sources)
    module, runner, declarations, ids = compile_exact(
        data, routes, NODES, PRIMITIVES, namespace=NAMESPACE, location=NAMESPACE,
        imports=IMPORTS, views=view, setup=setup, fixture_imports=PROBE_IMPORTS,
    )
    imports, calls = runner.split('def main : IO Unit := do\n',1)
    ordinary = [*setup]
    deletion = []
    for path, call in zip(routes,calls.splitlines()[len(setup):],strict=True):
        if path['target'] in TARGETS:
            deletion.append(call.replace('  probes ', '  coverageProbe '))
        else:
            ordinary.append(call)
    for identifier, (source,target,_,_,proof) in STEPS.items():
        ordinary.append(f'  SetCoverProbes.primitive "{identifier}" ({proof}) {DIRECT_SOURCES[source]} {view(target,False)}')
    return module, (imports.replace(f'import NPFormal.{NAMESPACE}',f'import {NAMESPACE}'),
                    ordinary, deletion), declarations, ids
