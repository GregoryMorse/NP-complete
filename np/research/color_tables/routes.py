"""Reuse typed graph, numeric and table paths after the two coloring adapters."""

from np.formal.generate_typed_routes import compile_exact
from np.research.graph_deletion.typed_routes import TARGETS
from np.research.maxsat import routes as maxsat
from np.research.steiner import routes as steiner


NAMESPACE = 'RegisteredColorTables'
IMPORTS = (*dict.fromkeys((*maxsat.IMPORTS, *steiner.IMPORTS)), 'ColorLocalEmission')
PROBE_IMPORTS = (*dict.fromkeys((*maxsat.PROBE_IMPORTS, *steiner.PROBE_IMPORTS)), 'ColorTableProbes')
SOURCES = {
    'list-3-coloring': ('listsProblem', 'toBinary', 'lists'),
    'precoloring-extension-3': ('precoloredProblem', 'preToBinary', 'pre'),
}
NODES = maxsat.NODES | steiner.NODES | {
    source: f'ColorTableBridge.{node}' for source, (node, _, _) in SOURCES.items()
}
STEPS = {
    f'GM04-{source}': (source, 'binary-csp', 'lists_to_csp', {'source_id': source},
                      f'(ColorTableBridge.{proof} false)')
    for source, (_, proof, _) in SOURCES.items()
}
PRIMITIVES = maxsat.PRIMITIVES | steiner.STEPS | STEPS


def selected(catalogue):
    return [route for route in catalogue['routes']
            if STEPS.keys() & set(route['steps']) and set(route['steps']) <= PRIMITIVES.keys()]


def view(problem, source):
    if source and problem in SOURCES:
        return f'ColorTableProbes.{SOURCES[problem][2]}Route'
    if not source and problem == 'steiner-tree':
        return steiner.view(problem, False)
    return maxsat.view(problem, source)


def generate(data, catalogue):
    routes = selected(catalogue)
    module, runner, declarations, ids = compile_exact(
        data, routes, NODES, PRIMITIVES, namespace=NAMESPACE, location=NAMESPACE,
        imports=IMPORTS, views=view, fixture_imports=PROBE_IMPORTS,
    )
    imports, calls = runner.split('def main : IO Unit := do\n', 1)
    ordinary, deletion = [], []
    for route, call in zip(routes, calls.splitlines(), strict=True):
        if route['target'] in TARGETS:
            deletion.append(call.replace('  probes ', '  coverageProbe '))
        else:
            ordinary.append(call)
    for compact in (False, True):
        for source, (_, proof, view_name) in SOURCES.items():
            identifier = f'{"compact" if compact else "GM04"}-{source}'
            replacement = 'preReduction' if source == 'precoloring-extension-3' else 'reduction'
            theorem = f'ColorLocalEmission.{replacement}' if compact else f'ColorTableBridge.{proof} false'
            ordinary.append(f'  SetCoverProbes.primitive "{identifier}" ({theorem})'
                            f' ColorTableProbes.{view_name}Direct (binaryView [])')
    return module, (imports.replace(f'import NPFormal.{NAMESPACE}', f'import {NAMESPACE}'),
                    ordinary, deletion), declarations, ids
