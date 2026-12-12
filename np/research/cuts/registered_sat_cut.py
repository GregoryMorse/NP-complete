"""Registry-matched typed proofs through SAT to anchored unweighted Max-Cut."""

from np.formal.generate_typed_routes import compile_exact
from np.model import CNF
from np.research.circuits import registered_circuit_cnf as circuit_cnf
from np.research.circuits.registered_sat_circuit import lean_cnf
from np.research.graph_deletion import registered_routes as deletion
from np.research.quadratic.registered_sat_qubo import primitives as base_primitives
from np.research.quadratic.verify_or_penalty import fixtures as cnf_fixtures
from np.research.set_matching import registered_routes as matching
from np.research.set_matching.verify_registered_routes import fixtures as base_fixtures


NAMESPACE = 'RegisteredSatCut'
CUT = 'max-cut'
STEPS = {
    f'K25-cut-{source}': (source,CUT,'sat_to_cut',{'source_id':source},f'(SatCutCompiler.{proof} false)')
    for source,proof in (('sat','sat'),('3sat','three'))
}
IMPORTS = (*circuit_cnf.IMPORTS,'WeightedCutSizes')
PROBE_IMPORTS = circuit_cnf.PROBE_IMPORTS
OMIT = {'dominating-set':(5,)}
FULL_WITNESS_LIMIT = 8192


def selected(data, catalogue):
    known = base_primitives(data) | STEPS
    return [route for route in catalogue['routes'] if route['counting'] == 'bijective'
            and STEPS.keys() & set(route['steps']) and set(route['steps']) <= known.keys()]


def direct_fixtures(source):
    cases = cnf_fixtures()+[
        CNF(0,((),())), CNF(4,((1,),(-4,),(-4,),(1,))),
        CNF(4,((1,),(-1,),(-3,))), CNF(4,((-4,),(-1,),(4,))),
        CNF(4,((-2,),)), CNF(2,((1,-1),)),
    ]
    return [p for p in cases if source == 'sat' or p.is_3cnf]


def direct_view(source):
    examples = map(lean_cnf,direct_fixtures(source))
    if source == '3sat':
        examples = (f'⟨{p},by decide⟩' for p in examples)
    kind = 'three' if source == '3sat' else 'sat'
    return f'(ofBoolean {{NumericRouteProbes.{kind} with samples := [{",".join(examples)}]}})'


def route_fixtures(domain):
    cases = circuit_cnf.fixtures() if domain == circuit_cnf.CIRCUIT else base_fixtures(domain)
    return [p for i,p in enumerate(cases) if i not in OMIT.get(domain,())]


def view(domain, source):
    if domain == CUT:
        return 'satCutView'
    if domain == circuit_cnf.CIRCUIT:
        return circuit_cnf.source_view()
    base = matching.view(domain,source)
    return f'(omitCutCases {list(OMIT[domain])} {base})' if source and domain in OMIT else base


def generate(data, catalogue):
    nodes = matching.NODES | {domain:deletion.raw_node(domain) for domain in deletion.KINDS}
    nodes[circuit_cnf.CIRCUIT] = 'BooleanCircuitModel.problem'
    module,runner,names,ids = compile_exact(
        data,selected(data,catalogue),nodes,base_primitives(data)|STEPS,namespace=NAMESPACE,location=NAMESPACE,
        imports=IMPORTS,views=view,fixture_imports=PROBE_IMPORTS,
    )
    prelude,calls = runner.split('def main : IO Unit := do\n',1)
    prelude = prelude.replace(f'import NPFormal.{NAMESPACE}',f'import {NAMESPACE}')
    prelude += '''
def omitCutCases {P : Problem} (omitted : List Nat) (v : View P) : View P :=
  {v with samples := (v.samples.zipIdx).filterMap (fun (sample,i) =>
    if i∈omitted then none else some sample)}

def satCutView : View CutBridge.problem :=
  { CutProbes.sourceView [] with
    worlds p := if p.n≤8 then 2^p.n else 257
    word p w :=
      let coordinates := (List.finRange p.n).filter (fun i =>
        decide (p.n≤CUT_FULL_WORD_LIMIT ∨ i.val<32 ∨ i.val%(p.n/96)=0 ∨ i.val+1=p.n))
      toJson (String.ofList (coordinates.map (fun i => if w.val i then '1' else '0'))) }
'''.replace('CUT_FULL_WORD_LIMIT',str(FULL_WITNESS_LIMIT))
    direct = [f'  SetCoverProbes.primitive "{key}" {proof} {direct_view(source)} {view(target,False)}'
              for key,(source,target,_,_,proof) in STEPS.items()]
    compact = [f'  SetCoverProbes.primitive "compact-{source}" (SatCutCompiler.{proof} true)'
               f' {direct_view(source)} {view(CUT,False)}'
               for source,proof in (('sat','sat'),('3sat','three'))]
    return module,(prelude+matching.fixture_definitions(),calls.splitlines(),direct,compact),names,ids
