"""Registry-matched typed proofs through the signed SAT-to-QUBO compiler."""

from np.formal.generate_typed_routes import compile_exact
from np.research.circuits import registered_circuit_cnf as circuit_cnf
from np.research.circuits.registered_sat_circuit import lean_cnf
from np.research.graph_deletion import registered_routes as deletion
from np.research.set_matching import registered_routes as matching, registered_sm10 as sm10

from .verify_or_penalty import fixtures


NAMESPACE = 'RegisteredSatQubo'
QUBO = 'qubo-threshold'
STEPS = {
    f'C04-{source}': (source, QUBO, 'sat_to_qubo', {'source_id':source}, f'SatQuadraticCompiler.{proof}')
    for source,proof in (('sat','sat'),('3sat','three'))
}
IMPORTS = (*circuit_cnf.IMPORTS, 'SatQuadraticCompiler')
PROBE_IMPORTS = circuit_cnf.PROBE_IMPORTS


def primitives(data):
    return deletion.tables(data) | matching.STEPS | sm10.STEPS | circuit_cnf.STEPS | STEPS


def selected(data, catalogue):
    known = primitives(data)
    return [route for route in catalogue['routes'] if route['counting'] == 'bijective'
            and STEPS.keys() & set(route['steps']) and set(route['steps']) <= known.keys()]


def direct_fixtures(source):
    return [p for p in fixtures() if source == 'sat' or p.is_3cnf]


def direct_view(source):
    examples = map(lean_cnf, direct_fixtures(source))
    if source == '3sat':
        examples = (f'⟨{p},by decide⟩' for p in examples)
    kind = 'three' if source == '3sat' else 'sat'
    return f'(ofBoolean {{NumericRouteProbes.{kind} with samples := [{",".join(examples)}]}})'


def view(domain, source):
    if domain == QUBO:
        return '(QuadraticProbes.sourceView [])'
    if domain == circuit_cnf.CIRCUIT:
        return circuit_cnf.source_view()
    return matching.view(domain, source)


def generate(data, catalogue):
    nodes = matching.NODES | {domain:deletion.raw_node(domain) for domain in deletion.KINDS}
    nodes[circuit_cnf.CIRCUIT] = 'BooleanCircuitModel.problem'
    module, runner, names, ids = compile_exact(
        data, selected(data, catalogue), nodes, primitives(data), namespace=NAMESPACE, location=NAMESPACE,
        imports=IMPORTS, views=view, fixture_imports=PROBE_IMPORTS,
    )
    prelude, calls = runner.split('def main : IO Unit := do\n',1)
    prelude = prelude.replace(f'import NPFormal.{NAMESPACE}', f'import {NAMESPACE}')
    direct = [f'  SetCoverProbes.primitive "{key}" {proof} {direct_view(source)} {view(target,False)}'
              for key,(source,target,_,_,proof) in STEPS.items()]
    return module,(prelude+matching.fixture_definitions(),calls.splitlines(),direct),names,ids
