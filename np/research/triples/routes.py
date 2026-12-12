"""Verify exact routes that start with an indexed signed-triple expansion."""

from np.formal.generate_typed_routes import compile_exact
from np.research.color_tables import routes as color_tables
from np.research.graph_deletion.typed_routes import TARGETS


NAMESPACE = 'RegisteredTriples'
IMPORTS = (*color_tables.IMPORTS, 'TripleMinimum')
PROBE_IMPORTS = (*color_tables.PROBE_IMPORTS, 'TripleProbes')
KINDS = {
    '1-in-3sat': 'exactOne',
    'positive-1-in-3sat': 'positiveExactOne',
    'nae-3sat': 'nae',
    'positive-nae-3sat': 'positiveNae',
    'normalized-nae-3sat': 'normalizedNae',
    'normalized-positive-nae-3sat': 'normalizedPositiveNae',
}
NODES = color_tables.NODES | {
    source: f'(TripleBridge.sourceProblem .{kind})' for source, kind in KINDS.items()
}
STEPS = {
    f'B01-{source}-{target}': (
        source, target, 'triple_to_cnf', {'width_three': narrow},
        f'(TripleBridge.{proof} .{kind})',
    )
    for source, kind in KINDS.items()
    for target, narrow, proof in (('sat', False, 'solve'), ('3sat', True, 'solveThree'))
}
PRIMITIVES = color_tables.PRIMITIVES | STEPS


def selected(catalogue):
    return [route for route in catalogue['routes']
            if STEPS.keys() & set(route['steps']) and set(route['steps']) <= PRIMITIVES.keys()]


def view(problem, source):
    if source and problem in KINDS:
        return f'(TripleProbes.view .{KINDS[problem]} false)'
    return color_tables.view(problem, source)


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
    for identifier, (source, target, _, _, theorem) in STEPS.items():
        ordinary.append(f'  SetCoverProbes.primitive "{identifier}" {theorem}'
                        f' (TripleProbes.view .{KINDS[source]} true) {view(target, False)}')
    return module, (imports.replace(f'import NPFormal.{NAMESPACE}', f'import {NAMESPACE}'),
                    ordinary, deletion), declarations, ids
