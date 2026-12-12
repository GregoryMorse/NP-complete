"""Extend the typed exact route inventory with the registered QUBO bridge."""

from np.formal.generate_typed_routes import compile_exact
from np.research.graph_deletion.typed_routes import TARGETS
from np.research.pseudo_boolean.routes import IMPORTS as BASE_IMPORTS, NODES as BASE_NODES
from np.research.pseudo_boolean.routes import PRIMITIVES as BASE_STEPS, PROBE_IMPORTS as BASE_PROBES
from np.research.pseudo_boolean.routes import view as base_view


NAMESPACE = 'RegisteredQuadratic'
IMPORTS = (*BASE_IMPORTS, 'QuadraticBridge')
PROBE_IMPORTS = (*BASE_PROBES, 'QuadraticProbes')
QUBO_ID = 'qubo-threshold'
PRIMITIVE = 'C05'
NODES = BASE_NODES | {QUBO_ID: 'QuadraticBridge.problem'}
STEPS = BASE_STEPS | {
    PRIMITIVE: (QUBO_ID, 'binary-ilp', 'qubo_to_ilp', {}, 'QuadraticBridge.reduction'),
}


def selected(catalogue):
    return [route for route in catalogue['routes']
            if PRIMITIVE in route['steps'] and set(route['steps']) <= STEPS.keys()]


def view(problem, source):
    if source and problem == QUBO_ID:
        return '(QuadraticProbes.sourceView)'
    return base_view(problem, source)


def generate(data, catalogue):
    routes = selected(catalogue)
    module, runner, declarations, ids = compile_exact(
        data, routes, NODES, STEPS, namespace=NAMESPACE, location=NAMESPACE,
        imports=IMPORTS, views=view, fixture_imports=PROBE_IMPORTS,
    )
    imports, calls = runner.split('def main : IO Unit := do\n',1)
    ordinary = [call for route, call in zip(routes,calls.splitlines(),strict=True)
                if route['target'] not in TARGETS]
    deletion = [call.replace('  probes ', '  coverageProbe ')
                for route, call in zip(routes,calls.splitlines(),strict=True)
                if route['target'] in TARGETS]
    for identifier, declaration in ((PRIMITIVE,'reduction'),('compact','compactReduction')):
        ordinary.append(f'  SetCoverProbes.primitive "{identifier}" QuadraticBridge.{declaration}'
                        f' (QuadraticProbes.sourceView QuadraticProbes.expanded) {view("binary-ilp",False)}')
    return module, (imports.replace(f'import NPFormal.{NAMESPACE}',f'import {NAMESPACE}'),
                    ordinary, deletion), declarations, ids
