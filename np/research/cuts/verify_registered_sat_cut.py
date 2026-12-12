"""Replay the normalized signed-cut tape, registered graph and two-path alternative."""

import json
from pathlib import Path

from np.families.cut_paths import models as path_models
from np.formulas import evaluate_formula, formula_spec, predict_parameters
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor
from np.registry import build_reduction, registry
from np.research.circuits.verify_registered_circuit_cnf import circuit_data
from np.research.graph_deletion.verify_registered_routes import summarize
from np.research.lean_checked_replay import checked_build
from np.research.set_matching.verify_registered_routes import code, data, words, world_size
from np.routing import build_route, route_registry

from .compact_sat_cut import compact_sat_to_cut
from .registered_sat_cut import (
    FULL_WITNESS_LIMIT, IMPORTS, NAMESPACE, PROBE_IMPORTS, STEPS, direct_fixtures, generate, route_fixtures, selected,
)


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BRIDGES = tuple('NPFormal.' + name for name in (
    'SatCutTape.complemented_and','SatCutTape.energy','SatCutTape.witnesses','SatCutTape.variables',
    'QuboSignedCut.raw_score','SignedCut.scale_dvd','SignedCut.normalized_accepts','QuboSignedCut.saturates',
    'HardPathGraph.graph_exact','WeightedCutExpansion.accepted_iff','WeightedCutExpansion.output_sizes',
    'SatCutUnits.unit_satisfied','SatCutUnits.sizes','SatCutCompiler.sat','SatCutCompiler.three',
))
BOUNDS = tuple('NPFormal.' + name for name in (
    'SignedCut.scale_largest','HardPathCuts.bundle_exact','HardPathCuts.one_path_ties',
    'WeightedCutExpansion.compact_dominates','WeightedCutExpansion.compact_strict',
))


def cut_word(w):
    n = len(w)
    if n <= FULL_WITNESS_LIMIT:
        return ''.join('1' if bit else '0' for bit in w)
    return ''.join('1' if bit else '0' for i,bit in enumerate(w)
                   if i < 32 or i % (n // 96) == 0 or i+1 == n)


def inventory(identifier, built, steps, independent=False):
    source,target = built.source,built.target
    assert target.size == built.predicted_size and count_factor(built) == 1
    originals = words(source)
    images = {}
    forward = []
    for w in originals:
        lifted = built.encode(w)
        assert target.accepts(lifted) and lifted not in images and built.decode(lifted) == w
        images[lifted] = w
        a,b = code(source,w),cut_word(lifted)
        forward.append([a,b,a])
    complete = target.graph.nvertices <= 8
    reverse = []
    if complete:
        accepted = words(target)
        assert set(images) == accepted
        for lifted in accepted:
            w = built.decode(lifted)
            assert w == images[lifted] and built.encode(w) == lifted
            a,b = code(source,w),cut_word(lifted)
            reverse.append([b,a,b])
    if independent:
        assert set(path_models(target)) == set(images)
    source_data = circuit_data(source) if hasattr(source,'ninputs') else data(source)
    target_data = dict(n=target.graph.nvertices,edges=list(map(list,target.graph.edges)),threshold=target.threshold)
    return dict(route=identifier,source=source_data,target=target_data,factors=[1]*len(steps),
                source_worlds=world_size(source),target_worlds=world_size(target) if complete else 0,
                complete=complete,forward=sorted(forward),reverse=sorted(reverse))


def main():
    memory = limit_memory(1450)
    definitions,catalogue = registry(),route_registry()
    module,(prelude,ordinary,direct,compact),names,ids = generate(definitions,catalogue)
    routes = selected(definitions,catalogue)
    declarations = [*BRIDGES,*BOUNDS,*(f'NPFormal.{NAMESPACE}.{name}{suffix}' for name in names
                                       for suffix in ('','_factor','_witnesses'))]
    entries = {row['id']:row for row in definitions['implementations']}
    decreases = dict(strict_vertices=0,strict_edges=0,independent=0)
    sampled_words = dict(direct=0,compact=0,exact=0)

    def direct_profiles(fast=False):
        for key,(source,*_) in STEPS.items():
            entry = entries[key]
            for p in direct_fixtures(source):
                ordinary = build_reduction(key,p)
                assert evaluate_formula(formula_spec(entry),entry,p) == predict_parameters(entry,p)
                assert predict_parameters(entry,p) == ordinary.target.parameters
                if fast:
                    built = compact_sat_to_cut(p,source_id=source)
                    n,m = built.target.graph.nvertices,len(built.target.graph.edges)
                    assert n <= ordinary.target.graph.nvertices and m <= len(ordinary.target.graph.edges)
                    decreases['strict_vertices'] += n < ordinary.target.graph.nvertices
                    decreases['strict_edges'] += m < len(ordinary.target.graph.edges)
                    oracle = n <= 24
                    decreases['independent'] += oracle
                    sampled_words['compact'] += n > FULL_WITNESS_LIMIT
                    yield inventory('compact-'+source,built,[key],independent=oracle)
                else:
                    sampled_words['direct'] += ordinary.target.graph.nvertices > FULL_WITNESS_LIMIT
                    yield inventory(key,ordinary,[key])

    def route_profiles():
        for r in routes:
            for p in route_fixtures(r['source']):
                built = build_route(r['id'],p)
                sampled_words['exact'] += built.target.graph.nvertices > FULL_WITNESS_LIMIT
                yield inventory(r['id'],built,r['steps'])

    local = ('quadratic','circuits','set_matching','graph_deletion','triples','color_tables','maxsat','steiner',
             'pseudo_boolean','set_cover_ilp','dominating_set','exact_one_reverse','nae_reverse')
    with checked_build(
        ROOT, modules=(*IMPORTS,*PROBE_IMPORTS), local_roots=(HERE,*(ROOT/'research'/p for p in local)),
        inputs=('research/cuts/registered_sat_cut.py','research/cuts/verify_registered_sat_cut.py',
                'research/cuts/compact_sat_cut.py','encodings/size_maps.py','transforms/cuts.py',
                'families/cuts.py','families/cut_paths.py'),
        receipts=('results/sat-qubo-lean.json',),
        namespace=NAMESPACE, generated=module, declarations=declarations,
    ) as (replay,metadata):
        def replay_groups(calls):
            for first in range(0,len(calls),6):
                group = ['  let finite := finiteSamples.toOption.getD []',
                         '  let binary := binarySamples.toOption.getD []',*calls[first:first+6]]
                yield from replay(prelude,group,len(group))

        stats = dict(direct=summarize(replay_groups(direct),direct_profiles()),
                     compact=summarize(replay_groups(compact),direct_profiles(fast=True)),
                     exact=summarize(replay_groups(ordinary),route_profiles()),decreases=decreases,
                     sampled_word_profiles=sampled_words)
    report = dict(successful=True,routes=ids,route_steps={r['id']:r['steps'] for r in routes},replay=stats,
                  memory=memory,peak_job_commit_bytes=peak_memory(),**metadata)
    (ROOT/'results/sat-cut-lean.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(stats,flush=True)


if __name__ == '__main__':
    main()
