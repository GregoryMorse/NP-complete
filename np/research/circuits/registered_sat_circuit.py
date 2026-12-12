"""Registry-matched proofs through the clause-bank SAT-to-circuit compiler."""

from itertools import product

from np.formal.generate_typed_routes import compile_exact
from np.model import CNF
from np.research.graph_deletion import registered_routes as deletion
from np.research.set_matching import registered_routes as matching, registered_sm10 as sm10


NAMESPACE = 'RegisteredSatCircuit'
CIRCUIT = 'circuit-sat'
STEPS = {
    f'B08-{source}': (source, CIRCUIT, 'sat_to_circuit', {'source_id': source},
                     f'SatCircuitCompiler.{proof}')
    for source, proof in (('sat', 'reduction'), ('3sat', 'three'))
}
IMPORTS = (*sm10.IMPORTS, 'SatCircuitCompiler')
PROBE_IMPORTS = (*sm10.PROBE_IMPORTS, 'CircuitProbes')


def selected(data, catalogue):
    known = deletion.tables(data).keys() | matching.STEPS.keys() | sm10.STEPS.keys() | STEPS.keys()
    return [route for route in catalogue['routes'] if route['counting'] == 'bijective'
            and STEPS.keys() & set(route['steps']) and set(route['steps']) <= known]


def direct_fixtures(source):
    cases = [
        (0, ()), (0, ((),)), (4, ()), (4, ((1,), (), (-1, 2))), (4, ((1,),)),
        (4, ((-1,),)), (2, ((1,), (-1,))), (3, ((-2, -2, 1), (-1, 1), (3,))),
        (4, ((-4, 3, -1), (-1, -3, 4), (2,), (-4, -4))),
        (3, tuple(product((1, -1), (2, -2), (3, -3)))),
    ]
    for width in range(1, 4):
        cases.extend((2, (row,)) for row in product((1, -1, 2, -2), repeat=width))
    if source == 'sat':
        cases.extend(((4, ((4, -1, -4, 2, 3),)), (3, ((2, 2, -1, -3), (-1, 3, 1, 3)))))
    return [CNF(n, rows, 3 if source == '3sat' else None) for n, rows in cases]


def lean_cnf(p):
    rows = '[' + ','.join('[' + ','.join(f'⟨{abs(lit)-1},{str(lit>0).lower()}⟩'
                                        for lit in row) + ']' for row in p.clauses) + ']'
    return f'⟨{p.nvars},{rows}⟩'


def direct_view(source):
    examples = map(lean_cnf, direct_fixtures(source))
    if source == '3sat':
        examples = (f'⟨{p},by decide⟩' for p in examples)
    kind = 'three' if source == '3sat' else 'sat'
    return f'(ofBoolean {{NumericRouteProbes.{kind} with samples := [{",".join(examples)}]}})'


def view(domain, source):
    return '(CircuitProbes.view [])' if domain == CIRCUIT else matching.view(domain, source)


def generate(data, catalogue):
    primitives = deletion.tables(data) | matching.STEPS | sm10.STEPS | STEPS
    # All selected paths terminate at the circuit and enter deletion through GD03.
    nodes = matching.NODES | {domain:deletion.raw_node(domain) for domain in deletion.KINDS}
    nodes[CIRCUIT] = 'BooleanCircuitModel.problem'
    module, runner, names, ids = compile_exact(
        data, selected(data, catalogue), nodes, primitives, namespace=NAMESPACE, location=NAMESPACE,
        imports=IMPORTS, views=view, fixture_imports=PROBE_IMPORTS,
    )
    prelude, calls = runner.split('def main : IO Unit := do\n', 1)
    prelude = prelude.replace(f'import NPFormal.{NAMESPACE}', f'import {NAMESPACE}')
    direct = [f'  SetCoverProbes.primitive "{key}" {proof} {direct_view(source)} {view(target,False)}'
              for key, (source,target,_,_,proof) in STEPS.items()]
    return module, (prelude + matching.fixture_definitions(), calls.splitlines(), direct), names, ids
