"""Registry-matched normalized and factor-six palette compositions."""

import re

from np.formal.generate_typed_routes import compile_exact
from np.research.circuits import registered_circuit_cnf as circuit_cnf
from np.research.graph_deletion import registered_routes as deletion
from np.research.quadratic.registered_sat_qubo import primitives as base_primitives
from np.research.set_matching import registered_routes as matching
from np.routing import approved_count_fallback

from . import registered_sat_palette as pre
from .verify_palette_layout import EXACT_IDS, RAW_IDS


NAMESPACE = 'RegisteredPaletteColors'
IMPORTS = (*pre.IMPORTS,'PalettePermutations')
PROBE_IMPORTS = (*pre.PROBE_IMPORTS,'UniformNaeProbes')


def destinations(ids, normalized):
    result = {}
    mode = 'normalized' if normalized else 'raw'
    for key in ids:
        source,target = key.removeprefix('K25-color-').split('-',1)
        width = 'Three' if source == '3sat' else 'Sat'
        result[key] = (source,target,'sat_to_coloring',{'source_id':source,'target_id':target},
                       f'PalettePermutations.{mode}{width}')
    return result


EXACT = destinations(EXACT_IDS,True)
RAW = destinations(RAW_IDS,False)
NODES = matching.NODES | {domain:deletion.raw_node(domain) for domain in deletion.KINDS} | {
    circuit_cnf.CIRCUIT:'BooleanCircuitModel.problem',
    **{target:'PalettePermutations.normalizedProblem' for _,target,*_ in EXACT.values()},
    **{target:'PalettePermutations.rawProblem' for _,target,*_ in RAW.values()},
}


def selected(data, catalogue, counted=False):
    terminal = RAW if counted else EXACT
    known = base_primitives(data) | terminal
    contract = 'constant_factor' if counted else 'bijective'
    return [route for route in catalogue['routes'] if route['counting'] == contract
            and route['steps'][-1] in terminal and set(route['steps']) <= known.keys()]


def view(domain, source):
    if domain==pre.PRE and source:
        return 'ColorTableProbes.preRoute'
    if domain=='graph-coloring' or domain=='3-coloring':
        return 'rawPaletteView'
    if domain=='normalized-graph-coloring' or domain=='normalized-3-coloring':
        return 'normalizedPaletteView'
    return pre.view(domain,source)


def generate(data, catalogue):
    known = base_primitives(data)
    module,runner,names,ids = compile_exact(
        data,selected(data,catalogue),NODES,known|EXACT,namespace=NAMESPACE,location=NAMESPACE,
        imports=IMPORTS,views=view,fixture_imports=PROBE_IMPORTS,
    )
    prelude,calls = runner.split('def main : IO Unit := do\n',1)
    prelude = prelude.replace(f'import NPFormal.{NAMESPACE}',f'import {NAMESPACE}')
    module = module.removesuffix(f'end NPFormal.{NAMESPACE}\n')
    entries = {entry['id']:entry for entry in data['implementations']}
    for key,(source,target,fn,options,_) in RAW.items():
        entry = entries[key]
        assert (entry['source'],entry['target'],entry['function'],entry['options']) == (source,target,fn,options)
        assert (entry['counting'],entry['count_factor']) == ('constant_factor',6)
    counted,count_names = [],[]
    for route in selected(data,catalogue,counted=True):
        assert approved_count_fallback(route,data)
        assert route['count_factor'] == 6
        key = route['id']
        name = 'r_' + re.sub(r'[^A-Za-z0-9]','_',key)
        source,target = NODES[route['source']],NODES[route['target']]
        path = f'.cons {RAW[route["steps"][-1]][4]} (.identity _)'
        for step in reversed(route['steps'][:-1]):
            path = f'.cons ({known[step][4]}).toUniform ({path})'
        module += '\n'.join((f'def {name} : Route {source} {target} := {path}',
            f'theorem {name}_factor (input : ({source}).Instance) : (factorTrace {name} input).prod = 6 := rfl',
            f'def {name}_witnesses (input : ({source}).Instance) :',
            f'    WitnessEquiv (Solutions {target} (evaluate {name} input)) (Solutions {source} input × Fin 6) :=',
            f'  (witnessed {name} input).trans ((WitnessEquiv.refl _).product (WitnessEquiv.finCast ({name}_factor input)))',
            '','',
        ))
        count_names.append(name)
        counted.append(f'  UniformNaeProbes.probes "{key}" {name} {view(route["source"],True)} {view(route["target"],False)}')
    module += f'end NPFormal.{NAMESPACE}\n'
    return module,(prelude+matching.fixture_definitions()+PALETTE_VIEWS,calls.splitlines(),counted),names,count_names,ids


PALETTE_VIEWS = '''
open PalettePermutations

def paletteWords (n : Nat) (k : Nat) (i : Fin n) : PaletteOR.Color :=
  ⟨(k/3^i.val)%3,Nat.mod_lt _ (by decide)⟩

def paletteGraph (g : ColorTableBridge.Graph) : Json := Json.mkObj (ColorTableProbes.graphData g)

def paletteProper (g : ColorTableBridge.Graph) (w : Fin g.n → PaletteOR.Color) :
    Decidable (ColorTableBridge.proper g (fun i => (w i).val)) := by
  unfold ColorTableBridge.proper
  infer_instance

def paletteGrowth {n : Nat} (w : Fin n → PaletteOR.Color) : Decidable (growth w) := by
  unfold growth
  infer_instance

def rawPaletteView : View rawProblem where
  samples := []
  data := paletteGraph
  worlds g := 3^g.n
  models g := (List.range (3^g.n)).filterMap (fun k =>
    let w := paletteWords g.n k
    letI := paletteProper g w
    if h : ColorTableBridge.proper g (fun i => (w i).val) then some ⟨w,h⟩ else none)
  word g w := toJson ((List.finRange g.n).map fun i => (w.val i).val)

def normalizedPaletteView : View normalizedProblem where
  samples := []
  data := paletteGraph
  worlds g := 3^g.n
  models g := (List.range (3^g.n)).filterMap (fun k =>
    let w := paletteWords g.n k
    letI := paletteProper g w
    letI := paletteGrowth w
    if h : ColorTableBridge.proper g (fun i => (w i).val) ∧ growth w then some ⟨w,h⟩ else none)
  word g w := toJson ((List.finRange g.n).map fun i => (w.val i).val)
'''
