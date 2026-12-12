"""Registry-matched compositions of the dense positive exact-one map."""

from np.formal.generate_typed_routes import compile_exact
from np.research.triples import routes as triples

from .routes import IMPORTS as SIGNED_IMPORTS, PRIMITIVES as SIGNED_PRIMITIVES


NAMESPACE = 'RegisteredPositiveExactOne'
IMPORTS = (*SIGNED_IMPORTS, 'ExactOnePositiveIndex')
PROBE_IMPORTS = triples.PROBE_IMPORTS
STEPS = {
    'B04-exact-positive': (
        '1-in-3sat', 'positive-1-in-3sat', 'exact_one_positive', {}, 'ExactOnePositiveIndex.exact',
    ),
}
PRIMITIVES = SIGNED_PRIMITIVES | STEPS


def selected(catalogue):
    return [route for route in catalogue['routes']
            if route['steps'][-1] in STEPS and set(route['steps']) <= PRIMITIVES.keys()]


def view(problem, source):
    if not source and problem == 'positive-1-in-3sat':
        return '(TripleProbes.view .positiveExactOne false)'
    return triples.view(problem, source)


def generate(data, catalogue):
    module, runner, declarations, identifiers = compile_exact(
        data, selected(catalogue), triples.NODES, PRIMITIVES, namespace=NAMESPACE,
        location=NAMESPACE, imports=IMPORTS, views=view, fixture_imports=PROBE_IMPORTS,
        setup=('  let finite := finiteSamples.toOption.getD []',
               '  let binary := binarySamples.toOption.getD []'),
    )
    imports, calls = runner.split('def main : IO Unit := do\n', 1)
    setup, ordinary = calls.splitlines()[:2], calls.splitlines()[2:]
    return module, (imports.replace(f'import NPFormal.{NAMESPACE}', f'import {NAMESPACE}'),
                    setup, ordinary), declarations, identifiers
