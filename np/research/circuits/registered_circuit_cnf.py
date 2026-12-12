"""Registry-matched proofs through the live-gate circuit-to-CNF compiler."""

from np.families.boolean import CircuitSAT
from np.formal.generate_numeric_routes import exact_declaration, validate_primitives
from np.research.nae_reverse.routes import RAW
from np.research.set_cover_ilp.verify_deletion_routes import PROBES
from np.research.graph_deletion.verify_fan import SAT_SOURCE
from np.routing import approved_count_fallback, approved_fallback

from . import registered_sat_circuit as forward


NAMESPACE = 'RegisteredCircuitCNF'
CIRCUIT = forward.CIRCUIT
TARGETS = forward.matching.TARGETS
STEPS = {
    f'B07-{target}': (CIRCUIT, target, 'circuit_to_cnf', {'width_three': target == '3sat'},
                     f'CircuitSatCompiler.{proof}')
    for target, proof in (('sat', 'sat'), ('3sat', 'three'))
}
IMPORTS = (*forward.IMPORTS, 'CircuitCosts')
PROBE_IMPORTS = forward.PROBE_IMPORTS


def selected(data, catalogue, counted=False):
    known = forward.deletion.tables(data).keys() | forward.matching.STEPS.keys() | forward.sm10.STEPS.keys() | STEPS.keys()
    if counted:
        known |= RAW.keys()
    mode = 'constant_factor' if counted else 'bijective'
    return [route for route in catalogue['routes'] if route['counting'] == mode
            and STEPS.keys() & set(route['steps']) and set(route['steps']) <= known]


def fixtures(direct=False):
    cases = [CircuitSAT(0, (), True), CircuitSAT(0, (), False), CircuitSAT(2, (('or', (0, 1)),), 2)]
    if not direct:
        return cases
    cases += [CircuitSAT(3, (('true', ()),), value) for value in (True, False, 0, 3)]
    cases += [CircuitSAT(0, ((gate, ()),), 0) for gate in ('true', 'false', 'and', 'or')]
    cases.extend(CircuitSAT(3, ((gate, args),), 3) for gate in ('and', 'or')
                 for args in ((), (1,), (1, 1), (2, 0), (1, 2, 0), (2, 0, 1, 0), (1, 0, 2, 0, 1)))
    cases.extend((
        CircuitSAT(2, (('true', ()), ('not', (0,)), ('xor', (3, 1)), ('false', ())), 4),
        CircuitSAT(2, (('true', ()), ('or', ()), ('and', ()), ('not', (0,)), ('xor', (5, 1)),
                       ('or', (2, 3, 4, 5, 6)), ('and', (6, 3)), ('or', (7, 8))), 9),
        CircuitSAT(3, (('false', ()), ('xor', (0, 1)), ('and', (2, 4, 4)), ('not', (5,))), 6),
        CircuitSAT(1, (('xor', (0, 0)),), 1),
        CircuitSAT(1, (('not', (0,)), ('xor', (0, 1))), 2),
    ))
    return cases


def lean_circuit(p):
    gates = []
    for op, args in p.gates:
        if op in ('false', 'true'):
            gates.append(f'.constant {op}')
        elif op == 'not':
            gates.append(f'.neg {args[0]}')
        elif op == 'xor':
            gates.append(f'.parity {args[0]} {args[1]}')
        else:
            literal = 'conj' if op == 'and' else 'disj'
            gates.append(f'.{literal} {list(args)}')
    output = f'.constant {str(p.output).lower()}' if type(p.output) is bool else f'.node {p.output}'
    return f'⟨{p.ninputs},[{",".join(gates)}],{output},by decide,by decide⟩'


def source_view(direct=False):
    return f'(CircuitProbes.view [{",".join(map(lean_circuit,fixtures(direct)))}])'


def generate(data, catalogue):
    routes = selected(data, catalogue)
    primitives = forward.deletion.tables(data) | forward.matching.STEPS | forward.sm10.STEPS | STEPS
    validate_primitives(data, primitives)
    nodes = forward.matching.NODES | {CIRCUIT:'BooleanCircuitModel.problem'}
    module = [*('import ' + name for name in IMPORTS), 'set_option autoImplicit false',
              'set_option warningAsError true', f'namespace NPFormal.{NAMESPACE}',
              'open ReductionRoute NumericRoutes TypedGraphRoutes', '']
    names, ids, ordinary, graph, counted = [], [], [], [], []
    for r in routes:
        assert approved_fallback(r, data), r['id']
        name, code = exact_declaration(r, nodes, primitives)
        assert name not in names
        names.append(name)
        ids.append(r['id'])
        module.extend(code)
        target = forward.matching.view(r['target'], False)
        covered = r['target'] in TARGETS
        probe = 'coverageProbe' if covered else 'probes'
        (graph if covered else ordinary).append(f'  {probe} "{r["id"]}" {name} {name}_factor {source_view()} {target}')
    for r in selected(data, catalogue, counted=True):
        assert approved_count_fallback(r, data) and r['count_factor'] == 2, r['id']
        name = 'r_' + r['id'].replace('-', '_')
        assert name.isidentifier() and name not in names
        names.append(name)
        source, target = nodes[r['source']], nodes[r['target']]
        path = '.identity _'
        for key in reversed(r['steps']):
            primitive = RAW[key][4] if key in RAW else f'({primitives[key][4]}).toUniform'
            path = f'.cons {primitive} ({path})'
        module.extend((
            f'def {name} : Route {source} {target} := {path}',
            f'theorem {name}_factor (input : ({source}).Instance) : (factorTrace {name} input).prod = 2 := rfl',
            f'def {name}_witnesses (input : ({source}).Instance) :',
            f'    WitnessEquiv (Solutions {target} (evaluate {name} input)) (Solutions {source} input × Fin 2) :=',
            f'  (witnessed {name} input).trans ((WitnessEquiv.refl _).product (WitnessEquiv.finCast ({name}_factor input)))',
            '',
        ))
        counted.append(f'  UniformNaeProbes.probes "{r["id"]}" {name} {source_view()}'
                       f' {forward.matching.view(r["target"], False)}')
    module.extend((f'end NPFormal.{NAMESPACE}', ''))
    prelude = (f'import {NAMESPACE}\n' + ''.join(f'import {name}\n' for name in PROBE_IMPORTS) +
               SAT_SOURCE + PROBES.replace('NPFormal.RegisteredCoverageDeletion', f'NPFormal.{NAMESPACE}'))
    direct = [f'  SetCoverProbes.primitive "{key}" {proof} {source_view(True)} {forward.matching.view(target,False)}'
              for key, (_,target,_,_,proof) in STEPS.items()]
    return '\n'.join(module), (prelude, ordinary, graph, direct, counted), names, ids
