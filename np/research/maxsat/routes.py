"""Extend the typed exact route inventory with the two SAT-to-MaxSAT encodings."""

from np.formal.generate_typed_routes import compile_exact
from np.research.cuts import routes as cuts
from np.research.pseudo_boolean.routes import DIRECT_SOURCES, view as base_view
from np.research.quadratic import routes as quadratic


NAMESPACE = 'RegisteredMaxSat'
IMPORTS = (*cuts.IMPORTS, 'QuadraticBridge', 'MaxSatBridge')
PROBE_IMPORTS = (*cuts.PROBE_IMPORTS, 'QuadraticProbes', 'MaxSatProbes')
NODES = cuts.NODES | quadratic.NODES | {
    'maxsat': 'MaxSatBridge.maxsatProblem',
    'weighted-partial-maxsat': 'MaxSatBridge.weightedProblem',
}
STEPS = {
    f'K25-maxsat-{source}{suffix}': (
        source,target,'sat_to_maxsat',{'source_id':source,'weighted':weighted},f'MaxSatBridge.{proof}',
    )
    for source,name in (('sat','Sat'),('3sat','Three'))
    for suffix,target,weighted,proof in (
        ('','maxsat',False,name.lower()),
        ('-weighted','weighted-partial-maxsat',True,'weighted'+name),
    )
}
PRIMITIVES = cuts.STEPS | quadratic.STEPS | STEPS


def selected(catalogue):
    return [r for r in catalogue['routes'] if STEPS.keys() & set(r['steps'])
            and set(r['steps']) <= PRIMITIVES.keys()]


def view(problem, source):
    if source and problem == cuts.SOURCE:
        return cuts.view(problem, True)
    if source and problem == quadratic.QUBO_ID:
        return quadratic.view(problem, True)
    if not source and problem == 'maxsat':
        return 'MaxSatProbes.softView'
    if not source and problem == 'weighted-partial-maxsat':
        return 'MaxSatProbes.weightedView'
    return base_view(problem,source)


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
    ordinary = calls.splitlines()[len(setup):]
    for identifier, (source,target,_,_,proof) in STEPS.items():
        ordinary.append(f'  SetCoverProbes.primitive "{identifier}" {proof}'
                        f' {DIRECT_SOURCES[source]} {view(target,False)}')
    ordinary.append('  SetCoverProbes.primitive "maxsat-multiplicity" MaxSatMultiplicity.reduction'
                    ' MaxSatProbes.compactSources MaxSatProbes.softView')
    return module, (imports.replace(f'import NPFormal.{NAMESPACE}',f'import {NAMESPACE}'),
                    setup, ordinary), declarations, ids
