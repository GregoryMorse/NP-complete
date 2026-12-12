"""Audit registered exact and factor-two routes ending in NAE."""

import re

from np.formal.generate_typed_routes import compile_exact
from np.research.triples import routes as triples
from np.routing import approved_count_fallback


NAMESPACE = 'RegisteredNaeReverse'
IMPORTS = (*triples.IMPORTS, 'NaeSizes')
PROBE_IMPORTS = (*triples.PROBE_IMPORTS, 'UniformNaeProbes')
NODES = triples.NODES
EXACT = {
    f'B03-{source}-normalized-nae-3sat': (source, 'normalized-nae-3sat', 'sat_to_nae',
                                         {'source_id': source, 'normalized': True},
                                         f'(NaeWitnesses.{proof} false)')
    for source, proof in (('sat', 'normalized'), ('3sat', 'normalizedThree'))
}
RAW = {
    f'B03-{source}-nae-3sat': (source, 'nae-3sat', 'sat_to_nae', {'source_id': source, 'normalized': False},
                              f'(NaeWitnesses.{proof} false)')
    for source, proof in (('sat', 'counted'), ('3sat', 'countedThree'))
}
PRIMITIVES = triples.PRIMITIVES | EXACT


def matching(catalogue, steps):
    eligible = PRIMITIVES.keys() | steps.keys()
    return [route for route in catalogue['routes']
            if route['steps'][-1] in steps and set(route['steps']) <= eligible]


def selected(catalogue):
    return matching(catalogue, EXACT)


def selected_counted(catalogue):
    return matching(catalogue, RAW)


def view(problem, source):
    if problem in ('nae-3sat', 'normalized-nae-3sat') and not source:
        return f'(TripleProbes.view .{triples.KINDS[problem]} false)'
    return triples.view(problem, source)


def generate(data, catalogue):
    exact_routes = selected(catalogue)
    module, runner, declarations, ids = compile_exact(
        data, exact_routes, NODES, PRIMITIVES, namespace=NAMESPACE, location=NAMESPACE,
        imports=IMPORTS, views=view, fixture_imports=PROBE_IMPORTS,
        setup=('  let finite := finiteSamples.toOption.getD []',
               '  let binary := binarySamples.toOption.getD []'),
    )
    module = module.removesuffix(f'end NPFormal.{NAMESPACE}\n')
    imports, calls = runner.split('def main : IO Unit := do\n', 1)
    imports = imports.replace(f'import NPFormal.{NAMESPACE}', f'import {NAMESPACE}', 1)
    setup, ordinary = calls.splitlines()[:2], calls.splitlines()[2:]
    counted, count_names = [], []
    entries = {entry['id']: entry for entry in data['implementations']}
    for identifier, (source, target, fn, options, _) in RAW.items():
        entry = entries[identifier]
        assert entry['counting'] == 'constant_factor' and entry['count_factor'] == 2
        assert (entry['source'], entry['target'], entry['function'], entry.get('options', {})) == (
            source, target, fn, options)
    for route in selected_counted(catalogue):
        assert approved_count_fallback(route, data)
        identifier = route['id']
        assert re.fullmatch(r'[A-Za-z0-9_-]+', identifier)
        name = 'r_' + re.sub(r'[^A-Za-z0-9]', '_', identifier)
        source, target = NODES[route['source']], NODES[route['target']]
        final = RAW[route['steps'][-1]][4]
        path = f'.cons {final} (.identity _)'
        for step in reversed(route['steps'][:-1]):
            path = f'.cons ({PRIMITIVES[step][4]}).toUniform ({path})'
        module += '\n'.join((
            f'def {name} : Route {source} {target} := {path}',
            f'theorem {name}_factor (input : ({source}).Instance) :',
            f'    (factorTrace {name} input).prod = 2 := rfl',
            f'def {name}_witnesses (input : ({source}).Instance) :',
            f'    WitnessEquiv (Solutions {target} (evaluate {name} input)) (Solutions {source} input × Fin 2) :=',
            f'  (witnessed {name} input).trans ((WitnessEquiv.refl _).product (WitnessEquiv.finCast ({name}_factor input)))',
            '', '',
        ))
        count_names.append(name)
        counted.append(f'  UniformNaeProbes.probes "{identifier}" {name}'
                       f' {view(route["source"],True)} {view(route["target"],False)}')
    module += f'end NPFormal.{NAMESPACE}\n'
    for is_compact in (False, True):
        mode = 'true' if is_compact else 'false'
        for source in ('sat', '3sat'):
            samples = 'DominationProbes.directSAT' if source == 'sat' else 'DominationProbes.directThree'
            suffix = 'Three' if source == '3sat' else ''
            prefix = 'compact' if is_compact else 'B03'
            ordinary.append(f'  SetCoverProbes.primitive "{prefix}-{source}-normalized-nae-3sat"'
                            f' (NaeWitnesses.normalized{suffix} {mode}) {samples}'
                            f' {view("normalized-nae-3sat",False)}')
            counted.append(f'  UniformNaeProbes.primitive "{prefix}-{source}-nae-3sat"'
                           f' (NaeWitnesses.counted{suffix} {mode}) {samples} {view("nae-3sat",False)}')
    return module, (imports, setup, ordinary, counted), declarations + count_names, ids
