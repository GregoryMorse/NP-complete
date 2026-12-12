"""Extend the signed-row route proofs with the exact Max-Cut bridge."""

from np.formal.generate_typed_routes import compile_exact
from np.research.graph_deletion.typed_routes import TARGETS
from np.research.pseudo_boolean.routes import IMPORTS as BASE_IMPORTS, NODES as BASE_NODES
from np.research.pseudo_boolean.routes import PRIMITIVES as BASE_STEPS, PROBE_IMPORTS as BASE_PROBES
from np.research.pseudo_boolean.routes import view as base_view


NAMESPACE = 'RegisteredCut'
IMPORTS = (*BASE_IMPORTS, 'CutBridge')
PROBE_IMPORTS = (*BASE_PROBES, 'CutProbes')
SOURCE = 'max-cut'
PRIMITIVE = 'K25-cut-ilp'
NODES = BASE_NODES | {SOURCE: 'CutBridge.problem'}
STEPS = BASE_STEPS | {PRIMITIVE: (SOURCE, 'binary-ilp', 'cut_to_ilp', {}, 'CutBridge.reduction')}


def selected(catalogue):
    return [route for route in catalogue['routes']
            if PRIMITIVE in route['steps'] and set(route['steps']) <= STEPS.keys()]


def view(problem, source):
    if source and problem == SOURCE:
        return '(CutProbes.sourceView)'
    return base_view(problem, source)


def generate(data, catalogue):
    routes = selected(catalogue)
    module, runner, declarations, ids = compile_exact(
        data, routes, NODES, STEPS, namespace=NAMESPACE, location=NAMESPACE,
        imports=IMPORTS, views=view, fixture_imports=PROBE_IMPORTS,
    )
    imports, calls = runner.split('def main : IO Unit := do\n',1)
    ordinary, graphs = [], []
    for route, call in zip(routes,calls.splitlines(),strict=True):
        if route['target'] in TARGETS:
            graphs.append(call.replace('  probes ', '  coverageProbe '))
        else:
            ordinary.append(call)
    ordinary.append(f'  SetCoverProbes.primitive "{PRIMITIVE}" CutBridge.reduction'
                    f' (CutProbes.sourceView CutProbes.direct) {view("binary-ilp",False)}')
    return module, (imports.replace(f'import NPFormal.{NAMESPACE}',f'import {NAMESPACE}'),
                    ordinary, graphs), declarations, ids
