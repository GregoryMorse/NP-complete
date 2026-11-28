"""Generate the exact registered routes covered by typed table endpoints."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from np.formal.generate_graph_routes import GRAPH_NODES, PRIMITIVE_MAP
from np.formal.generate_numeric_routes import VIEWS
from np.formal.generate_typed_routes import compile_exact
from np.registry import registry
from np.routing import route_registry


TABLE_STEPS = {
    'C06-sat': ('sat', 'finite-csp', 'sat_to_csp', {'source_id': 'sat'}, 'TableTyping.satToCSP'),
    'C06-3sat': ('3sat', 'finite-csp', 'sat_to_csp', {'source_id': '3sat'}, 'TableTyping.threeToCSP'),
    'C07': ('finite-csp', 'binary-csp', 'csp_to_binary', {}, 'TableTyping.toBinary'),
    'C08': ('binary-csp', 'finite-csp', 'binary_to_csp', {}, 'TableTyping.toFinite'),
    **{f'C09-{source}-{target}': (source, target, 'csp_to_cnf',
                                {'source_id': source, 'width_three': target == '3sat'},
                                'CSPCNF.' + stem + suffix)
       for source, stem in (('finite-csp', 'finite'), ('binary-csp', 'binary'))
       for target, suffix in (('sat', 'SAT'), ('3sat', '3SAT'))},
}
PRIMITIVES = PRIMITIVE_MAP | TABLE_STEPS | {
    'R02P': ('sat', '3sat', 'cnf_to_3cnf', {'parsimonious': True}, 'TypedCNF.exactPrefix'),
    'R03': ('3sat', 'sat', 'threecnf_to_cnf', {}, 'TypedCNF.inclusion'),
}
NODES = GRAPH_NODES | {'finite-csp': 'CSPCNF.finiteProblem', 'binary-csp': 'CSPCNF.binaryProblem'}
TABLE_VIEWS = {'finite-csp': ('finiteView', 'finite'), 'binary-csp': ('binaryView', 'binary')}


def csp_routes(routes):
    return [row for row in routes['routes']
            if set(row['steps']) & TABLE_STEPS.keys() and set(row['steps']) <= PRIMITIVES.keys()]


def probe_view(problem, source):
    if problem in VIEWS:
        return f'(ofBoolean NumericRouteProbes.{VIEWS[problem]})'
    if problem in TABLE_VIEWS:
        view, samples = TABLE_VIEWS[problem]
        return f'({view} {samples if source else "[]"})'
    assert problem in ('directed-hamiltonian-cycle', 'undirected-hamiltonian-cycle')
    return f'(graphView {"true" if problem == "directed-hamiltonian-cycle" else "false"})'


def compile_csp_routes(data, routes):
    return compile_exact(
        data, csp_routes(routes), NODES, PRIMITIVES,
        namespace='RegisteredCSPRoutes', location='CSP.RegisteredCSPRoutes',
        imports=('NPFormal.CSP.TableTyping', 'NPFormal.Hamiltonian.TypedGraphRoutes'),
        views=probe_view,
        setup=('  let finite ← IO.ofExcept finiteSamples', '  let binary ← IO.ofExcept binarySamples'),
    )


if __name__ == '__main__':
    module, runner, names, _ = compile_csp_routes(registry(), route_registry())
    formal = Path(__file__).parent
    (formal/'NPFormal/CSP/RegisteredCSPRoutes.lean').write_text(module, encoding='utf-8')
    (formal/'CSPRouteFixtures.lean').write_text(runner, encoding='utf-8')
    print('Generated typed table routes:', len(names))
