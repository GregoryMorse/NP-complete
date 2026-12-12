"""Typed registered paths through the SAT palette and precoloring adapters."""

from np.formal.generate_typed_routes import compile_exact
from np.model import CNF
from np.research.circuits import registered_circuit_cnf as circuit_cnf
from np.research.circuits.registered_sat_circuit import lean_cnf
from np.research.graph_deletion import registered_routes as deletion
from np.research.quadratic.registered_sat_qubo import primitives as base_primitives
from np.research.quadratic.verify_or_penalty import fixtures as cnf_fixtures
from np.research.set_matching import registered_routes as matching


NAMESPACE = 'RegisteredSatPalette'
PRE = 'precoloring-extension-3'
LISTS = 'list-3-coloring'
STEPS = {
    f'GM01-{source}': (source,PRE,'sat_to_precoloring',{'source_id':source},f'SatPaletteCompiler.{proof}')
    for source,proof in (('sat','sat'),('3sat','three'))
} | {'GM02':(PRE,LISTS,'precoloring_to_lists',{},'ColorTableBridge.preToLists')}
IMPORTS = (*circuit_cnf.IMPORTS,'SatPaletteCompiler')
PROBE_IMPORTS = (*circuit_cnf.PROBE_IMPORTS,'ColorTableProbes')


def selected(data, catalogue):
    known = base_primitives(data) | STEPS
    return [route for route in catalogue['routes'] if route['counting'] == 'bijective'
            and STEPS.keys() & set(route['steps']) and set(route['steps']) <= known.keys()]


def direct_fixtures(source):
    cases = cnf_fixtures()+[
        CNF(0,((),())), CNF(4,((1,),(-4,),(-4,),(1,))),
        CNF(4,((1,),(-1,),(-3,))), CNF(4,((-4,),(-1,),(4,))),
        CNF(4,((-2,),)), CNF(2,((1,-1),)), CNF(4,((1,1),(4,-4),(-2,3))),
    ]
    return [p for p in cases if source == 'sat' or p.is_3cnf]


def direct_view(source):
    examples = map(lean_cnf,direct_fixtures(source))
    if source == '3sat':
        examples = (f'⟨{p},by decide⟩' for p in examples)
    kind = 'three' if source == '3sat' else 'sat'
    return f'(ofBoolean {{NumericRouteProbes.{kind} with samples := [{",".join(examples)}]}})'


def view(domain, source):
    if domain == PRE:
        return 'ColorTableProbes.preDirect' if source else '(ColorTableProbes.preView [])'
    if domain == LISTS:
        return 'ColorTableProbes.listsRoute' if source else '(ColorTableProbes.listView [])'
    if domain == circuit_cnf.CIRCUIT:
        return circuit_cnf.source_view()
    return matching.view(domain,source)


def generate(data, catalogue):
    nodes = matching.NODES | {domain:deletion.raw_node(domain) for domain in deletion.KINDS}
    nodes |= {circuit_cnf.CIRCUIT:'BooleanCircuitModel.problem',PRE:'ColorTableBridge.precoloredProblem',
              LISTS:'ColorTableBridge.listsProblem'}
    module,runner,names,ids = compile_exact(
        data,selected(data,catalogue),nodes,base_primitives(data)|STEPS,namespace=NAMESPACE,location=NAMESPACE,
        imports=IMPORTS,views=view,fixture_imports=PROBE_IMPORTS,
    )
    prelude,calls = runner.split('def main : IO Unit := do\n',1)
    prelude = prelude.replace(f'import NPFormal.{NAMESPACE}',f'import {NAMESPACE}')
    direct = [f'  SetCoverProbes.primitive "{key}" {proof} '
              f'{view(source,True) if source == PRE else direct_view(source)} {view(target,False)}'
              for key,(source,target,_,_,proof) in STEPS.items()]
    return module,(prelude+matching.fixture_definitions(),calls.splitlines(),direct),names,ids
