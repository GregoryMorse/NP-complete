"""Compose the guarded incidence adapters with the typed SAT-to-deletion suffixes."""

from np.formal.generate_typed_routes import compile_exact
from np.research.dominating_set.routes import NODES as DOM_NODES, PRIMITIVES as DOM_STEPS
from np.research.graph_deletion.typed_routes import TARGETS


NAMESPACE = 'RegisteredCoverageDeletion'
IMPORTS = ('GuardedCoverage', 'DominatingCover', 'DeletionSatSource',
           'NPFormal.ExactCover.RegisteredExactCoverRoutes')
PROBE_IMPORTS = ('DominationProbes', 'DeletionSatDecision')
SET_STEPS = {'SC02-set-cover', 'SC02-hitting-set'}
TERMINALS = {
    'GD02-' + target: ('3sat', target, 'threecnf_to_deletion', {'target_id': target}, proof)
    for target, (_, proof) in TARGETS.items()
}
NODES = DOM_NODES | {target: f'({problem})' for target, (problem, _) in TARGETS.items()}
PRIMITIVES = DOM_STEPS | TERMINALS


def selected(catalogue):
    return [route for route in catalogue['routes']
            if route['steps'] and route['steps'][-1] in TERMINALS
            and SET_STEPS.intersection(route['steps']) and set(route['steps']) <= PRIMITIVES.keys()]


def view(problem, source):
    if source:
        return {
            'set-cover': 'SetCoverProbes.coverView SetCoverProbes.regular',
            'hitting-set': 'SetCoverProbes.hittingView SetCoverProbes.regular',
            'dominating-set': 'DominationProbes.domView DominationProbes.graphCases',
        }[problem]
    return {
        'feedback-vertex-set': 'fanView .forest',
        'odd-cycle-transversal': 'fanView .oddCycle',
        'directed-feedback-arc-set': 'portView',
    }[problem]


def generate(data, catalogue):
    rows = selected(catalogue)
    module, runner, declarations, ids = compile_exact(
        data, rows, NODES, PRIMITIVES, namespace=NAMESPACE, location=NAMESPACE, imports=IMPORTS,
        views=lambda problem, source: f'({view(problem, source)})', fixture_imports=PROBE_IMPORTS,
    )
    _, calls = runner.split('def main : IO Unit := do\n',1)
    return module, calls.replace('  probes ', '  coverageProbe '), declarations, ids
