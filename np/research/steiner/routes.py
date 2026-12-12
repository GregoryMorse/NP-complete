"""Use the typed weighted Steiner bridge in projected exact routes."""

from np.formal.generate_typed_routes import compile_exact
from np.research.cuts import routes as cuts
from np.research.quadratic import routes as quadratic
from np.research.maxsat.routes import view as source_view


NAMESPACE = 'RegisteredSteiner'
PRIMITIVE = 'K25-exact-steiner'
IMPORTS = (*cuts.IMPORTS, 'QuadraticBridge', 'SteinerBridge')
PROBE_IMPORTS = (*cuts.PROBE_IMPORTS, 'QuadraticProbes', 'SteinerProbes')
NODES = cuts.NODES | quadratic.NODES | {'steiner-tree': 'SteinerBridge.problem'}
STEPS = cuts.STEPS | quadratic.STEPS | {
    PRIMITIVE: ('exact-cover', 'steiner-tree', 'exact_to_steiner', {}, 'SteinerBridge.registered'),
}


def selected(catalogue):
    return [row for row in catalogue['routes']
            if PRIMITIVE in row['steps'] and set(row['steps']) <= STEPS.keys()]


def view(problem, source):
    if not source and problem == 'steiner-tree':
        return 'SteinerProbes.view'
    return source_view(problem, source)


def generate(data, catalogue):
    routes = selected(catalogue)
    sources = {route['source'] for route in routes}
    setup = tuple(f'  let {stem} ← IO.ofExcept {stem}Samples' for stem in ('finite','binary')
                  if f'{stem}-csp' in sources)
    module, runner, declarations, ids = compile_exact(
        data, routes, NODES, STEPS, namespace=NAMESPACE, location=NAMESPACE,
        imports=IMPORTS, views=view, setup=setup, fixture_imports=PROBE_IMPORTS,
    )
    imports, calls = runner.split('def main : IO Unit := do\n',1)
    ordinary = calls.splitlines()[len(setup):]
    for identifier, declaration in ((PRIMITIVE,'registered'),('steiner-compact','compact')):
        ordinary.append(f'  SetCoverProbes.primitive "{identifier}" SteinerBridge.{declaration}'
                        ' SteinerProbes.direct SteinerProbes.view')
    return module, (imports.replace(f'import NPFormal.{NAMESPACE}',f'import {NAMESPACE}'),
                    setup, ordinary), declarations, ids
