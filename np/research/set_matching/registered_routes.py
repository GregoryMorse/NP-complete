"""Route declarations sharing the typed matching and X3C adapters."""

import re

from np.families.set_matching import ExactThreeCover, PerfectThreeMatching, ThreeMatching
from np.formal.generate_numeric_routes import exact_declaration, validate_primitives
from np.research.graph_deletion import registered_routes as deletion
from np.research.graph_deletion.typed_routes import TARGETS
from np.research.nae_reverse.routes import RAW
from np.routing import approved_count_fallback, approved_fallback


NAMESPACE = 'RegisteredMatchingRoutes'
PERFECT = 'perfect-3-dimensional-matching'
THRESHOLD = '3-dimensional-matching'
NODES = deletion.NODES | {
    PERFECT: 'MatchingPorts.perfectProblem', THRESHOLD: 'MatchingPorts.thresholdProblem',
    'x3c': 'UniformThreeCover.problem',
}
STEPS = {
    'SM03': ('x3c', 'exact-cover', 'x3c_to_exact', {}, 'MatchingTransfers.x3cToCover'),
    'SM05': (PERFECT, 'x3c', 'perfect_matching_to_x3c', {}, 'MatchingPorts.toX3C'),
    'SM06': (PERFECT, THRESHOLD, 'perfect_to_matching', {}, 'MatchingPorts.toThreshold'),
    f'SM07-{PERFECT}': (PERFECT, 'set-packing', 'matching_to_packing', {'source_id': PERFECT},
                        'MatchingTransfers.perfectToPacking'),
    f'SM07-{THRESHOLD}': (THRESHOLD, 'set-packing', 'matching_to_packing', {'source_id': THRESHOLD},
                          'MatchingTransfers.thresholdToPacking'),
    **{f'SM04-{target}-{mode}': ('x3c', target, 'x3c_to_cnf',
        {'width_three': target == '3sat', 'encoding': mode}, f'(UniformThreeCover.{proof} .{mode})')
       for target, proof in (('sat', 'sat'), ('3sat', 'three')) for mode in ('auto', 'direct', 'counter')},
}
IMPORTS = (*deletion.IMPORTS, 'MatchingTransfers')
PROBE_IMPORTS = (*deletion.PROBE_IMPORTS, 'MatchingProbes')
FAMILY = {PERFECT: 'perfect', THRESHOLD: 'threshold', 'x3c': 'x3c'}


def selected(data, catalogue, counted=False):
    known = deletion.tables(data).keys() | STEPS.keys()
    if counted:
        known |= RAW.keys()
    mode = 'constant_factor' if counted else 'bijective'
    return [route for route in catalogue['routes'] if route['counting'] == mode
            and STEPS.keys() & set(route['steps']) and set(route['steps']) <= known]


def samples(domain, direct=False):
    if domain == PERFECT:
        cases = [PerfectThreeMatching(0, ()), PerfectThreeMatching(2, ((0,0,0),(1,1,1),(0,1,1),(1,0,0))),
                 PerfectThreeMatching(1, ())]
        if direct:
            cases.extend([PerfectThreeMatching(1, ((0,0,0),)),
                          PerfectThreeMatching(2, tuple((a,b,c) for a in range(2) for b in range(2) for c in range(2))),
                          PerfectThreeMatching(3, ((2,0,1),(0,2,0),(1,1,2),(2,2,2)))])
        return cases
    if domain == THRESHOLD:
        rows = ((1,0,1),(0,0,0),(2,1,0),(0,1,1))
        cases = [ThreeMatching((0,0,0), (), 0), ThreeMatching((3,2,2), rows, 2),
                 ThreeMatching((3,2,2), rows, 3)]
        if direct:
            cases.extend(ThreeMatching((3,2,2), rows, k) for k in (-2**128, -1, 0, 1, 2**128))
        return cases
    if domain == 'x3c':
        cases = [ExactThreeCover(0, ()), ExactThreeCover(6, ((0,2,4),(1,3,5),(0,3,5),(1,2,4))),
                 ExactThreeCover(3, ())]
        if direct:
            cases.extend((ExactThreeCover(3, ((0,1,2),)),
                          ExactThreeCover(9, ((0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,1,7),(0,1,8),
                                              (3,4,5),(6,7,8)))))
        return cases
    return deletion.graph_samples(domain, direct) if domain in deletion.KINDS else None


def lean_instance(p):
    if isinstance(p, ExactThreeCover):
        rows = '[' + ','.join('[' + ','.join(map(str,row)) + ']' for row in p.sets) + ']'
        return f'(MatchingProbes.coverOf {p.universe} {rows} (by decide) (by decide) (by decide) (by decide))'
    triples = '[' + ','.join(f'({a},{b},{c})' for a,b,c in p.triples) + ']'
    if isinstance(p, PerfectThreeMatching):
        return f'(⟨{p.part_size},{triples},by decide⟩ : MatchingPorts.Perfect)'
    x,y,z = p.part_sizes
    return f'(⟨⟨{x},{y},{z},{triples},by decide⟩,({p.threshold})⟩ : MatchingPorts.Threshold)'


def view(domain, source, direct=False):
    if domain in FAMILY:
        kind = FAMILY[domain]
        name = f'{kind}Direct' if direct else f'{kind}Samples'
        return f'(MatchingProbes.{kind}View {name if source else "[]"})'
    if domain in deletion.KINDS and source:
        return deletion.view_source(domain, direct)
    return deletion.view_target(domain) if not source else deletion.positive_nae.view(domain, True)


def fixture_definitions():
    kind_type = {'perfect':'MatchingPorts.Perfect', 'threshold':'MatchingPorts.Threshold',
                 'x3c':'UniformThreeCover.Instance'}
    return '\n'.join(f'def {kind}{"Direct" if direct else "Samples"} : List {kind_type[kind]} :=\n'
                     f'  [{", ".join(map(lean_instance, samples(domain, direct)))}]'
                     for domain, kind in FAMILY.items() for direct in (False,True)) + '\n'


def generate(data, catalogue):
    primitives = deletion.tables(data) | STEPS
    validate_primitives(data, primitives)
    module = [*('import ' + name for name in IMPORTS), 'set_option autoImplicit false',
              'set_option warningAsError true', f'namespace NPFormal.{NAMESPACE}',
              'open ReductionRoute NumericRoutes TypedGraphRoutes', '']
    names, ids, ordinary, graph, counted = [], [], [], [], []
    for r in selected(data, catalogue):
        assert approved_fallback(r, data), r['id']
        name, code = exact_declaration(r, NODES, primitives)
        names.append(name)
        ids.append(r['id'])
        module.extend(code)
        call = 'coverageProbe' if r['target'] in TARGETS else 'probes'
        (graph if r['target'] in TARGETS else ordinary).append(
            f'  {call} "{r["id"]}" {name} {name}_factor {view(r["source"], True)} {view(r["target"], False)}')
    for r in selected(data, catalogue, counted=True):
        assert approved_count_fallback(r, data) and r['count_factor'] == 2
        assert re.fullmatch(r'[A-Za-z0-9_-]+',r['id'])
        name = 'r_' + re.sub(r'[^A-Za-z0-9]', '_', r['id'])
        source, target = NODES[r['source']], NODES[r['target']]
        path = '.identity _'
        for step in reversed(r['steps']):
            constructor = RAW[step][4] if step in RAW else f'({primitives[step][4]}).toUniform'
            path = f'.cons {constructor} ({path})'
        module.extend((
            f'def {name} : Route {source} {target} := {path}',
            f'theorem {name}_factor (input : ({source}).Instance) : (factorTrace {name} input).prod = 2 := rfl',
            f'def {name}_witnesses (input : ({source}).Instance) :',
            f'    WitnessEquiv (Solutions {target} (evaluate {name} input)) (Solutions {source} input × Fin 2) :=',
            f'  (witnessed {name} input).trans ((WitnessEquiv.refl _).product (WitnessEquiv.finCast ({name}_factor input)))',
            '',
        ))
        names.append(name)
        counted.append(f'  UniformNaeProbes.probes "{r["id"]}" {name} {view(r["source"], True)} {view(r["target"], False)}')
    direct = [f'  SetCoverProbes.primitive "{identifier}" {proof} {view(source,True,True)} {view(target,False)}'
              for identifier,(source,target,_,_,proof) in STEPS.items()]
    module.extend((f'end NPFormal.{NAMESPACE}', ''))
    return '\n'.join(module), (ordinary, graph, counted, direct), names, ids
