"""Registry-matched compositions through the shared set-relation ILP constructor."""

from np.families.set_matching import PerfectThreeMatching, SetPacking, ThreeMatching
from np.formal.generate_numeric_routes import exact_declaration, validate_primitives
from np.research.circuits import registered_sat_circuit
from np.research.color_tables import palette_count_routes
from np.research.cuts import registered_sat_cut
from np.research.graph_deletion.typed_routes import TARGETS
from np.research.graph_deletion.verify_fan import SAT_SOURCE
from np.research.hamiltonian_ports import registered_sat_ports as ports, registered_sat_suffixes as suffixes
from np.research.quadratic import registered_sat_qubo
from np.research.set_cover_ilp.verify_deletion_routes import PROBES
from np.routing import approved_fallback

from . import registered_routes as matching


NAMESPACE = 'RegisteredMatchingILP'
PACKING = 'set-packing'
ILP = 'binary-ilp'
THRESHOLD, PERFECT = matching.THRESHOLD, matching.PERFECT
STEPS = {
    f'SM09-{domain}': (domain,ILP,'set_relation_to_ilp',{'source_id':domain},proof)
    for domain,proof in ((PACKING,'SetRelationILP.packing'),('x3c','MatchingILP.x3c'),
                         (THRESHOLD,'MatchingILP.matching'),(PERFECT,'MatchingILP.perfect'))
}
IMPORTS = (*suffixes.IMPORTS, 'MatchingILP', 'SetRelationSizes', 'SetRelationExtremes',
           'SatCircuitCompiler', 'WeightedCutSizes', 'PalettePermutations')
PROBE_IMPORTS = (*suffixes.PROBE_IMPORTS, 'CutProbes')
NODES = palette_count_routes.NODES | suffixes.NODES | {domain:f'({node})' for domain,(node,_) in TARGETS.items()}
GRAPHS = {suffixes.DHC,suffixes.UHC}


def primitives(data):
    return (ports.primitives(data) | suffixes.SUFFIXES | registered_sat_circuit.STEPS |
            registered_sat_cut.STEPS | palette_count_routes.EXACT | STEPS)


def selected(data, catalogue):
    known = primitives(data)
    return [r for r in catalogue['routes'] if r['counting'] == 'bijective' and
            STEPS.keys() & set(r['steps']) and set(r['steps']) <= known.keys()]


def ordinary_view(domain):
    if domain == registered_sat_cut.CUT:
        return 'matchingCutView'
    if domain == registered_sat_circuit.CIRCUIT:
        return '(CircuitProbes.view [])'
    if domain == registered_sat_qubo.QUBO:
        return registered_sat_qubo.view(domain, False)
    return palette_count_routes.view(domain, False)


def target_view(domain):
    if domain in TARGETS:
        return {
            'feedback-vertex-set': '(fanView .forest)',
            'odd-cycle-transversal': '(fanView .oddCycle)',
            'directed-feedback-arc-set': 'portView',
        }[domain]
    return ordinary_view(domain)


def route_samples(row):
    domain = row['source']
    if domain != THRESHOLD or row['target'] in {'sat','3sat','pseudo-boolean-sat'}:
        return None
    singleton = ((0,0,0),)
    return [ThreeMatching((0,0,0),(),0),
            *(ThreeMatching((1,1,1),singleton,k) for k in (0,1,2)),
            ThreeMatching((1,2,2),((0,0,0),(0,1,1)),0)]


def generate(data, catalogue):
    known = primitives(data)
    validate_primitives(data,known)
    lines = [*('import ' + i for i in dict.fromkeys(IMPORTS)), 'set_option autoImplicit false',
             'set_option warningAsError true', f'namespace NPFormal.{NAMESPACE}',
             'open ReductionRoute TypedGraphRoutes NumericRoutes', '']
    names, ids, calls = [], [], []
    for row in selected(data,catalogue):
        assert approved_fallback(row,data), row['id']
        kind = row['target']
        terms = known
        cnf_path = suffixes.pivot(row,known) if kind in suffixes.DESTINATIONS else None
        if kind in GRAPHS:
            assert row['steps'][-1] in ports.STEPS
            cnf_path = row['steps']
        if cnf_path:
            step = cnf_path[-1]
            cnf = known[step][0]
            directed = step.startswith('H03')
            if not directed and kind not in GRAPHS:
                term = 'SatCycleSuffixes.symmetricSat' if cnf == 'sat' else 'SatCycleSuffixes.symmetricThree'
                terms = known | {step: (*known[step][:4],term)}
        name, body = exact_declaration(row,NODES,terms)
        lines.extend(body)
        names.append(name)
        ids.append(row['id'])
        label = f'"{row["id"]}" {name} {name}_factor'
        source = matching.view(row['source'],True)
        examples = route_samples(row)
        if examples is not None:
            source = f'(MatchingProbes.thresholdView [{", ".join(map(matching.lean_instance,examples))}])'
        if cnf_path:
            clausal = '.identity _'
            for step in reversed(cnf_path[:-1]):
                clausal = f'.cons ({known[step][4]}).toUniform ({clausal})'
            lines.extend((f'def {name}_prefix : Route {NODES[row["source"]]} {NODES[cnf]} :=',
                          f'  {clausal}', ''))
            as_cnf = 'id' if cnf == 'sat' else 'Subtype.val'
            if kind in GRAPHS:
                call = f'SatPortRouteProbes.probes "{row["id"]}" {ports.WITNESS_VERTEX_CAP} '
                call += f'{name} {name}_factor {name}_prefix {as_cnf} {source}'
            else:
                view = 'SatCycleSuffixProbes.' + suffixes.DESTINATIONS[kind][1]
                call = (f'SatCycleSuffixProbes.probes "{row["id"]}" {str(directed).lower()} {name} {name}_factor '
                        f'{name}_prefix {as_cnf} {source} {view}')
        else:
            runner = 'coverageProbe' if kind in TARGETS else 'probes'
            call = f'{runner} {label} {source} {target_view(kind)}'
        calls.append('  ' + call)
    lines.extend((f'end NPFormal.{NAMESPACE}', ''))
    prelude = [f'import {NAMESPACE}', *('import ' + i for i in dict.fromkeys(PROBE_IMPORTS)),
               SAT_SOURCE, f'open Lean NPFormal NPFormal.CSPRouteProbes NPFormal.{NAMESPACE}',
               PROBES.replace('NPFormal.RegisteredCoverageDeletion', f'NPFormal.{NAMESPACE}'),
               matching.fixture_definitions(), palette_count_routes.PALETTE_VIEWS, CUT_VIEW]
    return '\n'.join(lines), ('\n'.join(prelude), calls), names, ids


def direct_samples(domain):
    if domain == PACKING:
        return [
            SetPacking(0,(),0),SetPacking(0,((),()),2),SetPacking(0,((),()),3),
            SetPacking(3,((0,1),(0,1),(),(2,)),1),
            SetPacking(3,((0,1,2),(0,1),(0,),(1,),(2,),()),-2**128),
            SetPacking(3,((0,),(1,),(2,),()),0),
        ]
    cases = matching.samples(domain,True)
    if domain == THRESHOLD:
        return cases + [ThreeMatching((2**128,1,1),((2**128-1,0,0),),1),
                        ThreeMatching((3,3,3),((2,1,0),(0,2,1),(1,0,2)),0)]
    if domain == PERFECT:
        return cases + [PerfectThreeMatching(2**128,((2**128-1,0,0),))]
    return cases


def packing_view(cases):
    def item(p):
        sets = '['+','.join('['+','.join(map(str,row))+']' for row in p.sets)+']'
        return f'SetPackingProbes.fromRows ({p.universe},{sets},({p.threshold}))'
    return '({SetPackingProbes.packingView with samples := ['+', '.join(map(item,cases))+']})'


def direct_calls():
    modes = {THRESHOLD:'threshold',PERFECT:'perfect','x3c':'x3c'}
    calls = []
    for key,(source,_,_,_,proof) in STEPS.items():
        cases = direct_samples(source)
        if source == PACKING:
            view = packing_view(cases)
        else:
            mode = modes[source]
            view = f'(MatchingProbes.{mode}View [{", ".join(map(matching.lean_instance,cases))}])'
        calls.append(f'  SetCoverProbes.primitive "{key}" {proof} {view} (ofBoolean NumericRouteProbes.ilp)')
    return calls


CUT_VIEW = '''
def matchingCutView : View CutBridge.problem :=
  { CutProbes.sourceView [] with
    worlds p := if p.n≤8 then 2^p.n else 257
    word p w :=
      let coordinates := (List.finRange p.n).filter (fun i =>
        decide (p.n≤CUT_LIMIT ∨ i.val<32 ∨ i.val%(p.n/96)=0 ∨ i.val+1=p.n))
      toJson (String.ofList (coordinates.map (fun i => if w.val i then '1' else '0'))) }
'''.replace('CUT_LIMIT',str(registered_sat_cut.FULL_WITNESS_LIMIT))
