"""Generate the registry-matched Hamiltonian-to-numeric certificates."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from np.formal.generate_numeric_routes import NODES, PRIMITIVES, VIEWS, exact_declaration, validate_primitives
from np.registry import registry
from np.routing import approved_fallback, route_registry


GRAPH_STEPS = {
    'H01-dhc-3sat': ('directed-hamiltonian-cycle', '3sat', 'cycle_to_cnf',
                    {'width_three': True}, 'cycleThreeOf true'),
    'H01-uhc-3sat': ('undirected-hamiltonian-cycle', '3sat', 'cycle_to_cnf',
                    {'width_three': True}, 'cycleThreeOf false'),
}
GRAPH_NODES = {**NODES, 'directed-hamiltonian-cycle': '(cycleProblem true)',
               'undirected-hamiltonian-cycle': '(cycleProblem false)'}
PRIMITIVE_MAP = PRIMITIVES | GRAPH_STEPS | {
    'K25-sum-partition': (*PRIMITIVES['K25-sum-partition'][:4], 'bufferedPartition'),
}


def graph_routes(routes):
    return [row for row in routes['routes']
            if row['steps'][0] in GRAPH_STEPS and set(row['steps']) <= PRIMITIVE_MAP.keys()]


def compile_graph_routes(data, routes):
    validate_primitives(data, PRIMITIVE_MAP)
    module = ['import NPFormal.Hamiltonian.TypedGraphRoutes', 'set_option autoImplicit false',
              'set_option warningAsError true', '', 'namespace NPFormal.RegisteredGraphRoutes',
              'open ReductionRoute NumericRoutes TypedGraphRoutes', '']
    probes, names, identifiers = [], [], []
    for row in graph_routes(routes):
        assert approved_fallback(row, data), row['id']
        name, declarations = exact_declaration(row, GRAPH_NODES, PRIMITIVE_MAP)
        assert name not in names
        names.append(name)
        identifiers.append(row['id'])
        module.extend(declarations)
        mode = 'true' if row['source'] == 'directed-hamiltonian-cycle' else 'false'
        probes.append(f'  exactProbes "{row["id"]}" {mode} {name} {VIEWS[row["target"]]}')
    module += ['end NPFormal.RegisteredGraphRoutes', '']
    runner = ('import NPFormal.Hamiltonian.RegisteredGraphRoutes\n'
              'import NPFormal.Testing.GraphRouteProbes\n'
              'open Lean NPFormal.RegisteredGraphRoutes NPFormal.GraphRouteProbes NPFormal.NumericRouteProbes\n'
              'def main : IO Unit := do\n' + '\n'.join(probes + ['  traversalProbes', '']))
    return '\n'.join(module), runner, names, identifiers


if __name__ == '__main__':
    module, fixtures, names, _ = compile_graph_routes(registry(), route_registry())
    formal = Path(__file__).parent
    (formal/'NPFormal/Hamiltonian/RegisteredGraphRoutes.lean').write_text(module, encoding='utf-8')
    (formal/'GraphRouteFixtures.lean').write_text(fixtures, encoding='utf-8')
    print('Generated graph routes:', len(names))
