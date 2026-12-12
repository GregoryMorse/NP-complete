"""Replay registered palette graphs, ordered vertex colors and count inverses."""

import json
from math import prod
from pathlib import Path

from np.families.color_lists import ListColoring3, Precoloring3, color_lists, models as color_models
from np.formulas import evaluate_formula, formula_spec, predict_parameters
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor
from np.registry import build_reduction, registry
from np.research.circuits import registered_circuit_cnf as circuit_cnf
from np.research.circuits.verify_registered_circuit_cnf import circuit_data
from np.research.graph_deletion.verify_registered_routes import summarize
from np.research.lean_checked_replay import checked_build
from np.research.set_matching.verify_registered_routes import code, data, fixtures, words, world_size
from np.routing import build_route, route_registry

from .registered_sat_palette import IMPORTS, LISTS, NAMESPACE, PRE, PROBE_IMPORTS, STEPS, direct_fixtures, generate, selected
from .verify import DIRECT, packet


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BRIDGES = tuple('NPFormal.' + name for name in (
    'PaletteOR.full_cell','PaletteLayout.append','PaletteCells.negLaw','PaletteCells.orLaw',
    'PaletteTape.literal_value','PaletteTape.emit_valid','PaletteTrim.graph_proper','PaletteTrim.fixed_iff',
    'PaletteTrim.witnesses','SatPaletteCompiler.impossible_no_model','SatPaletteCompiler.sat','SatPaletteCompiler.three',
    'ColorTableBridge.preToLists',
))
BOUNDS = tuple('NPFormal.PaletteOR.' + name for name in ('only_available','indispensable','fixed_word_minimum'))


def color_packet(source):
    if isinstance(source,(Precoloring3,ListColoring3)):
        return packet(source)
    if hasattr(source,'ninputs'):
        return circuit_data(source)
    return data(source)


def inventory(identifier, built, steps, exhaustive=False):
    source,target = built.source,built.target
    assert target.size == built.predicted_size and count_factor(built) == 1
    source_color = isinstance(source,(Precoloring3,ListColoring3))
    originals = color_models(source) if source_color else words(source)
    source_size = prod(map(len,color_lists(source))) if source_color else world_size(source)
    images = {}
    forward = []
    for w in originals:
        lifted = built.encode(w)
        assert target.accepts(lifted) and lifted not in images and built.decode(lifted) == w
        images[lifted] = w
        a = list(w) if source_color else code(source,w)
        forward.append([a,list(lifted),a])
    capacity = prod(map(len,color_lists(target)))
    complete = capacity <= 256
    reverse = []
    if complete or exhaustive:
        accepted = set(color_models(target))
        assert set(images) == accepted
        for lifted in accepted:
            w = built.decode(lifted)
            assert w == images[lifted] and built.encode(w) == lifted
            if complete:
                a = list(w) if source_color else code(source,w)
                reverse.append([list(lifted),a,list(lifted)])
    return dict(route=identifier,source=color_packet(source),target=color_packet(target),factors=[1]*len(steps),
                source_worlds=source_size,target_worlds=capacity if complete else 0,
                complete=complete,forward=sorted(forward),reverse=sorted(reverse))


def main():
    memory = limit_memory(1450)
    definitions,catalogue = registry(),route_registry()
    module,(prelude,ordinary,direct),names,ids = generate(definitions,catalogue)
    routes = selected(definitions,catalogue)
    declarations = [*BRIDGES,*BOUNDS,*(f'NPFormal.{NAMESPACE}.{name}{suffix}' for name in names
                                       for suffix in ('','_factor','_witnesses'))]
    entries = {row['id']:row for row in definitions['implementations']}

    def direct_profiles():
        for key,(source,*_) in STEPS.items():
            entry = entries[key]
            for p in DIRECT[PRE] if source == PRE else direct_fixtures(source):
                built = build_reduction(key,p)
                assert evaluate_formula(formula_spec(entry),entry,p) == predict_parameters(entry,p)
                assert predict_parameters(entry,p) == built.target.parameters
                yield inventory(key,built,[key],exhaustive=True)

    def route_profiles():
        for route in routes:
            cases = circuit_cnf.fixtures() if route['source'] == circuit_cnf.CIRCUIT else fixtures(route['source'])
            for p in cases:
                yield inventory(route['id'],build_route(route['id'],p),route['steps'])

    local = ('quadratic','circuits','set_matching','graph_deletion','triples','maxsat','steiner','cuts',
             'pseudo_boolean','set_cover_ilp','dominating_set','exact_one_reverse','nae_reverse')
    with checked_build(
        ROOT, modules=(*IMPORTS,*PROBE_IMPORTS), local_roots=(HERE,*(ROOT/'research'/p for p in local)),
        inputs=('research/color_tables/registered_sat_palette.py','research/color_tables/verify_registered_sat_palette.py',
                'encodings/graph_map_sizes.py','encodings/size_maps.py','transforms/coloring.py','transforms/graph_maps.py',
                'families/color_lists.py','families/coloring.py'),
        receipts=('results/sat-qubo-lean.json','results/color-table-routes-lean.json'),
        namespace=NAMESPACE, generated=module, declarations=declarations,
    ) as (replay,metadata):
        def replay_groups(calls):
            for start in range(0,len(calls),6):
                group = ['  let finite := finiteSamples.toOption.getD []',
                         '  let binary := binarySamples.toOption.getD []',*calls[start:start+6]]
                yield from replay(prelude,group,len(group))

        stats = dict(direct=summarize(replay_groups(direct),direct_profiles()),
                     exact=summarize(replay_groups(ordinary),route_profiles()))
    report = dict(successful=True,routes=ids,route_steps={r['id']:r['steps'] for r in routes},replay=stats,
                  memory=memory,peak_job_commit_bytes=peak_memory(),**metadata)
    (ROOT/'results/sat-palette-lean.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(stats,flush=True)


if __name__ == '__main__':
    main()
