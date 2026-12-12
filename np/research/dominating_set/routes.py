"""Generate the registered exact compositions that use the domination adapters."""

from np.formal.generate_typed_routes import compile_exact
from np.research.set_cover_ilp.routes import NODES as BASE_NODES, PRIMITIVES as BASE_STEPS, view as base_view


STEPS = {
    'K25-dom-sat': ('sat', 'dominating-set', 'sat_to_dominating', {'source_id': 'sat'},
                    'SatDomination.reduction'),
    'K25-dom-3sat': ('3sat', 'dominating-set', 'sat_to_dominating', {'source_id': '3sat'},
                     'SatDomination.three'),
    'K25-dom-cover': ('dominating-set', 'set-cover', 'dominating_to_cover', {'compact': True},
                      'DominatingCover.compact'),
}
PRIMARY = ('DominatingCover', 'SatDomination', 'SatDominationSizes', 'DominationBlock')
NODES = BASE_NODES | {'dominating-set': 'DominatingCover.problem'}
PRIMITIVES = BASE_STEPS | STEPS
NAMESPACE = 'RegisteredDominationRoutes'
IMPORTS = ('DominationBlock', 'GuardedCoverage', 'NPFormal.ExactCover.RegisteredExactCoverRoutes')
PROBE_IMPORTS = ('DominationProbes', 'NPFormal.Testing.SetPackingProbes',
                 'NPFormal.Testing.ExactCoverRouteProbes')


def route_rows(catalogue):
    return [row for row in catalogue['routes']
            if set(row['steps']) & STEPS.keys() and set(row['steps']) <= PRIMITIVES.keys()]


def view(problem, source):
    if problem == 'dominating-set':
        return '(DominationProbes.domView DominationProbes.graphCases)'
    return base_view(problem, source)


def generate(data, catalogue):
    rows = route_rows(catalogue)
    sources = {row['source'] for row in rows}
    setup = tuple(f'  let {stem} ← IO.ofExcept {stem}Samples' for stem in ('finite', 'binary')
                  if f'{stem}-csp' in sources)
    module, runner, declarations, ids = compile_exact(
        data, rows, NODES, PRIMITIVES, namespace=NAMESPACE, location=NAMESPACE,
        imports=IMPORTS, views=view, fixture_imports=PROBE_IMPORTS, setup=setup)
    direct_sources = {
        'sat': 'DominationProbes.directSAT',
        '3sat': 'DominationProbes.directThree',
        'dominating-set': '(DominationProbes.domView (DominationProbes.graphCases ++ DominationProbes.extraGraphs))',
    }
    direct = [f'  SetCoverProbes.primitive "{key}" ({term}) {direct_sources[source]} {view(target, False)}'
              for key, (source, target, _, _, term) in STEPS.items()]
    # The focused driver keeps generated modules alongside the other local
    # proof modules so the same command can also use existing library output.
    runner = runner.replace(f'import NPFormal.{NAMESPACE}', f'import {NAMESPACE}', 1)
    runner = runner.replace('def main : IO Unit := do', 'set_option linter.unusedVariables false\ndef main : IO Unit := do', 1)
    return module, runner + '\n'.join(direct) + '\n', declarations, ids
