"""Check palette sizing and the labeled-color factor-six codec."""

from itertools import permutations
import json
from pathlib import Path

from np.families.coloring import coloring_models
from np.formulas import predict_parameters
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor, recover_count
from np.registry import build_reduction, registry
from np.research.circuits.registered_sat_circuit import lean_cnf
from np.research.lean_checked_replay import checked_build
from np.research.set_matching.verify_registered_routes import code, words

from .registered_sat_palette import direct_fixtures


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LAYOUT = tuple('NPFormal.' + name for name in (
    'PaletteFullCell.attainable','PaletteFullCell.edge_loss','PaletteFullCell.fixed_word_minimum',
    'PaletteSizes.plan_size','PaletteSizes.trim_edges','PaletteSizes.retained_minimum',
    'PaletteAnchors.plan_use','PaletteAnchors.retained_count','PaletteAnchors.live_order',
))
PHASE = tuple('NPFormal.PalettePermutations.' + name for name in (
    'factorSix','rawSat','rawThree','normalized_iff','normalizedSat','normalizedThree',
))
RAW_IDS = tuple(f'K25-color-{source}-{target}' for source in ('sat','3sat')
                for target in ('graph-coloring','3-coloring'))
EXACT_IDS = tuple(f'K25-color-{source}-normalized-{target}' for source in ('sat','3sat')
                  for target in ('graph-coloring','3-coloring'))
TAGS = tuple(permutations(range(3)))
PRELUDE = '''import PaletteLayoutAudit
import NPFormal.Testing.CSPRouteProbes

open Lean NPFormal NPFormal.CSPRouteProbes NPFormal.PalettePermutations

def paletteWord {n : Nat} (w : Fin n → PaletteOR.Color) : Json :=
  toJson ((List.finRange n).map fun i => (w i).val)

def emit (_name : String) (p : CNF) : IO Unit := do
  let base := ofBoolean NumericRouteProbes.sat
  let norm := normalizedSat.witnesses p
  let raw := rawSat.witnesses p
  let pre := SatPaletteCompiler.output p
  let graph := normalizedSat.map p
  let exact := (base.models p).map (fun a =>
    let b := norm.encode a
    Json.arr #[base.word p a,paletteWord b.val,base.word p (norm.decode b)])
  let labeled := (base.models p).flatMap (fun a => (List.finRange 6).map (fun t =>
    let b := raw.decode (a,t)
    let r := raw.encode b
    Json.arr #[base.word p a,toJson t.val,paletteWord b.val,base.word p r.1,toJson r.2.val]))
  let fixed := (List.finRange pre.graph.n).filterMap pre.fixed
  IO.println (Json.mkObj [
    ("source",base.data p),("graph",Json.mkObj [("n",toJson graph.n),
      ("edges",toJson (graph.edges.map fun (a,b) => (a.val,b.val)))]),
    ("pre_size",toJson [pre.graph.n,pre.graph.edges.length,fixed.length]),
    ("exact",toJson exact),("labeled",toJson labeled)]).compress
'''


def inventory(p, definitions):
    registered = {k:build_reduction(k,p) for k in (*RAW_IDS,*EXACT_IDS)
                  if k.startswith('K25-color-sat-') or p.is_3cnf}
    raw = registered['K25-color-sat-3-coloring']
    norm = registered['K25-color-sat-normalized-3-coloring']
    pre = build_reduction('GM01-sat',p).target
    expected = predict_parameters(definitions['GM01-sat'],p)
    assert expected == pre.parameters
    for k,built in registered.items():
        assert predict_parameters(definitions[k],p) == built.target.parameters
        assert raw.target.graph == built.target.graph
        assert count_factor(built) == (6 if k in RAW_IDS else 1)
    source = words(p)
    exact,labeled = [],[]
    images,tagged = set(),set()
    for w in source:
        canonical = norm.encode(w)
        assert norm.decode(canonical) == w
        k = code(p,w)
        exact.append([k,list(canonical),k])
        images.add(canonical)
        for variant in registered.values():
            assert variant.encode(w) == canonical and variant.decode(canonical) == w
        for j,tag in enumerate(TAGS):
            assignment = tuple(tag[c] for c in canonical)
            assert assignment not in tagged and raw.target.accepts(assignment) and raw.decode(assignment) == w
            tagged.add(assignment)
            labeled.append([k,j,list(assignment),k,j])
    assert images == set(coloring_models(norm.target))
    assert tagged == set(coloring_models(raw.target))
    assert recover_count(raw,len(tagged)) == len(source)
    return dict(source=dict(n=p.nvars,clauses=list(map(list,p.clauses))),
                graph=dict(n=raw.target.graph.nvertices,edges=list(map(list,raw.target.graph.edges))),
                pre_size=[pre.graph.nvertices,len(pre.graph.edges),len(pre.fixed)],
                exact=sorted(exact),labeled=sorted(labeled))


def main():
    memory = limit_memory(1450)
    definitions = {d['id']:d for d in registry()['implementations']}
    profiles = direct_fixtures('sat')
    probes = [f'  emit "profile-{i}" ({lean_cnf(p)})' for i,p in enumerate(profiles)]
    with checked_build(
        ROOT, modules=('PaletteFullCell','PaletteAnchors','PalettePermutations'), local_roots=(HERE,),
        inputs=('research/color_tables/verify_palette_layout.py','transforms/coloring.py',
                'encodings/size_maps.py','encodings/graph_map_sizes.py','families/coloring.py'),
        receipts=(), namespace='PaletteLayoutAudit',
        generated='import PaletteFullCell\nimport PaletteAnchors\nimport PalettePermutations\n',
        declarations=LAYOUT+PHASE,
    ) as (replay,metadata):
        counts = dict(profiles=0,exact_witnesses=0,labeled_witnesses=0)
        for start in range(0,len(profiles),20):
            group = probes[start:start+20]
            for record,p in zip(replay(PRELUDE,group,len(group)),profiles[start:start+20],strict=True):
                record['exact'].sort()
                record['labeled'].sort()
                assert record == inventory(p,definitions), p
                counts['profiles'] += 1
                counts['exact_witnesses'] += len(record['exact'])
                counts['labeled_witnesses'] += len(record['labeled'])
    report = dict(successful=True,replay=counts,raw_primitives=RAW_IDS,exact_primitives=EXACT_IDS,
                  memory=memory,peak_job_commit_bytes=peak_memory(),**metadata)
    (ROOT/'results/sat-palette-layout-lean.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(counts,flush=True)


if __name__ == '__main__':
    main()
