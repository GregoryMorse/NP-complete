"""Registry-matched routes through the signed-to-positive NAE map."""

import re

from np.formal.generate_typed_routes import compile_exact
from np.research.triples import routes as triples
from np.routing import approved_count_fallback

from . import routes as signed


NAMESPACE = 'RegisteredPositiveNae'
IMPORTS = (*signed.IMPORTS, 'PositiveNaeWitnesses')
PROBE_IMPORTS = signed.PROBE_IMPORTS
STEPS = {
    f'B06-{source}': (source, target, 'nae_positive', {}, f'(PositiveNaeWitnesses.exact {mode})')
    for source, target, mode in (
        ('nae-3sat', 'positive-nae-3sat', 'false'),
        ('normalized-nae-3sat', 'normalized-positive-nae-3sat', 'true'),
    )
}
PRIMITIVES = signed.PRIMITIVES | STEPS


def selected(catalogue):
    return [r for r in catalogue['routes'] if r['counting'] == 'bijective'
            and r['steps'][-1] in STEPS and set(r['steps']) <= PRIMITIVES.keys()]


def selected_counted(catalogue):
    known = PRIMITIVES.keys() | signed.RAW.keys()
    return [r for r in catalogue['routes'] if r['counting'] == 'constant_factor'
            and r['steps'][-1] in STEPS and set(r['steps']) <= known]


def view(problem, source):
    if not source and problem in ('positive-nae-3sat', 'normalized-positive-nae-3sat'):
        return f'(TripleProbes.view .{triples.KINDS[problem]} false)'
    return signed.view(problem, source)


def generate(data, catalogue):
    module, runner, declarations, ids = compile_exact(
        data, selected(catalogue), signed.NODES, PRIMITIVES, namespace=NAMESPACE,
        location=NAMESPACE, imports=IMPORTS, views=view, fixture_imports=PROBE_IMPORTS,
        setup=('  let finite := finiteSamples.toOption.getD []',
               '  let binary := binarySamples.toOption.getD []'),
    )
    module = module.removesuffix(f'end NPFormal.{NAMESPACE}\n')
    imports, calls = runner.split('def main : IO Unit := do\n', 1)
    imports = imports.replace(f'import NPFormal.{NAMESPACE}', f'import {NAMESPACE}', 1)
    setup, ordinary = calls.splitlines()[:2], calls.splitlines()[2:]
    checked = {entry['id']: entry for entry in data['implementations']}
    for identifier, (source, target, function, options, _) in signed.RAW.items():
        entry = checked[identifier]
        assert entry['counting'] == 'constant_factor' and entry['count_factor'] == 2
        assert (entry['source'], entry['target'], entry['function'], entry.get('options', {})) == (
            source, target, function, options)
    counted, definitions = [], []
    for r in selected_counted(catalogue):
        assert approved_count_fallback(r, data) and r['count_factor'] == 2
        identifier = r['id']
        assert re.fullmatch(r'[A-Za-z0-9_-]+', identifier)
        name = 'r_' + re.sub(r'[^A-Za-z0-9]', '_', identifier)
        source, target = signed.NODES[r['source']], signed.NODES[r['target']]
        path = '.identity _'
        for step in reversed(r['steps']):
            primitive = (signed.RAW[step][4] if step in signed.RAW else
                         f'({PRIMITIVES[step][4]}).toUniform')
            path = f'.cons {primitive} ({path})'
        definitions.extend((
            f'def {name} : Route {source} {target} := {path}',
            f'theorem {name}_factor (input : ({source}).Instance) :',
            f'    (factorTrace {name} input).prod = 2 := rfl',
            f'def {name}_witnesses (input : ({source}).Instance) :',
            f'    WitnessEquiv (Solutions {target} (evaluate {name} input)) (Solutions {source} input × Fin 2) :=',
            f'  (witnessed {name} input).trans ((WitnessEquiv.refl _).product (WitnessEquiv.finCast ({name}_factor input)))',
            '',
        ))
        declarations.append(name)
        counted.append(f'  UniformNaeProbes.probes "{identifier}" {name}'
                       f' {view(r["source"], True)} {view(r["target"], False)}')
    for identifier, (source, target, _, _, proof) in STEPS.items():
        ordinary.append(f'  SetCoverProbes.primitive "{identifier}" {proof}'
                        f' (TripleProbes.view .{triples.KINDS[source]} true) {view(target, False)}')
    module += '\n'.join([*definitions, f'end NPFormal.{NAMESPACE}', ''])
    return module, (imports, setup, ordinary, counted), declarations, ids
