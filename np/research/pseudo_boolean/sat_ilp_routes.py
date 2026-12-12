"""Registered exact paths using the direct clausal ILP adapter."""

from np.formal.generate_typed_routes import compile_exact
from np.research.circuits import registered_circuit_cnf as circuit_cnf
from np.research.color_tables import registered_sat_palette as palette
from np.research.graph_deletion import registered_routes as deletion
from np.research.quadratic.registered_sat_qubo import primitives as base_primitives
from np.research.set_matching import registered_routes as matching


NAMESPACE = 'RegisteredSatILP'
IMPORTS = (*palette.IMPORTS,'SatILP')
PROBE_IMPORTS = palette.PROBE_IMPORTS
STEPS = {
    f'L01-{source}': (source,'binary-ilp','cnf_to_ilp',{'source_id':source},f'SatILP.{proof}')
    for source,proof in (('sat','sat'),('3sat','three'))
}
NODES = matching.NODES | {domain:deletion.raw_node(domain) for domain in deletion.KINDS} | {
    circuit_cnf.CIRCUIT:'BooleanCircuitModel.problem',palette.PRE:'ColorTableBridge.precoloredProblem',
    palette.LISTS:'ColorTableBridge.listsProblem',
}


def primitives(data):
    return base_primitives(data) | palette.STEPS | STEPS


def selected(data, catalogue):
    known = primitives(data)
    return [route for route in catalogue['routes'] if route['counting'] == 'bijective'
            and STEPS.keys() & set(route['steps']) and set(route['steps']) <= known.keys()]


def view(domain, source):
    if domain == palette.PRE and source:
        return 'ColorTableProbes.preRoute'
    return palette.view(domain,source)


def generate(data, catalogue):
    module,runner,names,ids = compile_exact(
        data,selected(data,catalogue),NODES,primitives(data),namespace=NAMESPACE,location=NAMESPACE,
        imports=IMPORTS,views=view,fixture_imports=PROBE_IMPORTS,
    )
    prelude,calls = runner.split('def main : IO Unit := do\n',1)
    prelude = prelude.replace(f'import NPFormal.{NAMESPACE}',f'import {NAMESPACE}')
    direct = [f'  SetCoverProbes.primitive "{key}" {proof} {palette.direct_view(source)} {view(target,False)}'
              for key,(source,target,_,_,proof) in STEPS.items()]
    return module,(prelude+matching.fixture_definitions(),calls.splitlines(),direct),names,ids
