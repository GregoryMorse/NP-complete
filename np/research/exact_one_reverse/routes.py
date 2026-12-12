"""Registry-matched exact routes ending at the signed exact-one compiler."""

from np.formal.generate_typed_routes import compile_exact
from np.research.triples import routes as triples


NAMESPACE = 'RegisteredExactOneReverse'
IMPORTS = (*triples.IMPORTS, 'ExactOneWitnesses', 'ExactOneSizes')
PROBE_IMPORTS = triples.PROBE_IMPORTS
STEPS = {
    f'B02-{source}': (source, '1-in-3sat', 'sat_to_exact_one', {'source_id': source},
                     f'(ExactOneWitnesses.{proof} false)')
    for source, proof in (('sat', 'exact'), ('3sat', 'exactThree'))
}
PRIMITIVES = triples.PRIMITIVES | STEPS


def selected(catalogue):
    return [route for route in catalogue['routes']
            if route['steps'][-1] in STEPS and set(route['steps']) <= PRIMITIVES.keys()]


def view(problem, source):
    if not source and problem == '1-in-3sat':
        return '(TripleProbes.view .exactOne false)'
    return triples.view(problem, source)


def generate(data, catalogue):
    module, runner, declarations, ids = compile_exact(
        data, selected(catalogue), triples.NODES, PRIMITIVES, namespace=NAMESPACE,
        location=NAMESPACE, imports=IMPORTS, views=view, fixture_imports=PROBE_IMPORTS,
        setup=('  let finite := finiteSamples.toOption.getD []',
               '  let binary := binarySamples.toOption.getD []'),
    )
    imports, calls = runner.split('def main : IO Unit := do\n', 1)
    setup, ordinary = calls.splitlines()[:2], calls.splitlines()[2:]
    for mode in ('false', 'true'):
        for source, proof, fixture in (
            ('sat', 'exact', 'directSAT'), ('3sat', 'exactThree', 'directThree'),
        ):
            identifier = f'{"B02" if mode == "false" else "compact"}-{source}'
            ordinary.append(f'  SetCoverProbes.primitive "{identifier}"'
                            f' (ExactOneWitnesses.{proof} {mode}) DominationProbes.{fixture}'
                            f' {view("1-in-3sat", False)}')
    return module, (imports.replace(f'import NPFormal.{NAMESPACE}', f'import {NAMESPACE}'),
                    setup, ordinary), declarations, ids
