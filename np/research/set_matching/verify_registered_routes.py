"""Check matching and X3C witness codecs against the registered Python routes."""

import json
from pathlib import Path

from np.families.deletions import oracle_work
from np.families.set_matching import ExactThreeCover, MatchingRelation, exact_three_oracle, matching_oracle
from np.formulas import evaluate_formula, formula_spec, predict_parameters
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor, recover_count
from np.registry import build_reduction, registry
from np.research.graph_deletion.check_tight_cover import target_census
from np.research.graph_deletion.verify_registered_routes import (
    code, data as base_data, samples as base_samples, summarize, words as base_words, world_size,
)
from np.research.graph_deletion.verify_fan import SAT_SOURCE
from np.research.lean_checked_replay import checked_build
from np.research.nae_reverse.routes import RAW
from np.research.set_cover_ilp.verify_deletion_routes import PROBES
from np.routing import build_route, route_registry

from .registered_routes import (
    IMPORTS, NAMESPACE, PROBE_IMPORTS, STEPS, TARGETS, fixture_definitions, generate, samples, selected,
)


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BRIDGES = tuple('NPFormal.' + name for name in (
    'MatchingPorts.full_axis_iff', 'MatchingPorts.tight_threshold', 'MatchingPorts.toThreshold',
    'MatchingPorts.exact_incidence', 'MatchingPorts.toX3C', 'MatchingPorts.threshold_dimensions',
    'MatchingPorts.x3c_dimensions', 'MatchingTransfers.x3cToCover', 'MatchingTransfers.packing_valid',
    'MatchingTransfers.thresholdToPacking', 'MatchingTransfers.perfectToPacking',
    'MatchingTransfers.packing_dimensions', 'UniformThreeCover.sat', 'UniformThreeCover.three',
))
BOUNDS = tuple('NPFormal.' + name for name in (
    'MatchingBinaryMinimum.second_new_row', 'MatchingBinaryMinimum.two_matching_lower_bound',
    'MatchingBinaryMinimum.freeBit', 'MatchingBinaryMinimum.free_bit_minimum',
    'MatchingBinaryMinimum.free_bit_attained', 'MatchingTransfers.injective_port_minimum',
    'MatchingTransfers.identity_threshold_necessary', 'MatchingTransfers.identity_threshold_width_minimum',
))


def fixtures(domain, direct=False):
    found = samples(domain, direct)
    return base_samples(domain, direct) if found is None else found


def data(p):
    if isinstance(p, MatchingRelation):
        return dict(parts=list(p.part_sizes), bound=p.threshold, triples=list(map(list,p.triples)))
    if isinstance(p, ExactThreeCover):
        return dict(universe=p.universe, sets=list(map(list,p.sets)))
    return base_data(p)


def words(p):
    enumerated = set(base_words(p))
    if isinstance(p, MatchingRelation):
        assert enumerated == set(matching_oracle(p))
    if isinstance(p, ExactThreeCover):
        assert enumerated == set(exact_three_oracle(p))
    return enumerated


def inventory(identifier, built, steps, uniform=False):
    source, target = built.source, built.target
    original_words = words(source)
    factor = 2 if uniform else 1
    assert target.size == built.predicted_size and count_factor(built) == factor
    image = {}
    forward = []
    for w in original_words:
        out = built.encode(w)
        if uniform:
            assert not out[0]
            lifts = (out, tuple(not bit for bit in out))
        else:
            lifts = (out,)
        for tag, lifted in enumerate(lifts):
            assert lifted not in image and target.accepts(lifted) and built.decode(lifted) == w
            image[lifted] = w, tag
            a, b = code(source, w), code(target, lifted)
            forward.append([a,tag,b,a,int(lifted[0])] if uniform else [a,b,a])
    capacity = world_size(target)
    complete = capacity <= 256
    reverse = []
    if complete:
        models = words(target)
        assert set(image) == models and recover_count(built, len(models)) == len(original_words)
        for lifted in models:
            w, tag = image[lifted]
            assert built.decode(lifted) == w
            canonical = built.encode(w)
            assert (tuple(not bit for bit in canonical) if tag else canonical) == lifted
            a, b = code(source, w), code(target, lifted)
            reverse.append([b,a,tag,b] if uniform else [b,a,b])
    return dict(route=identifier, source=data(source), target=data(target),
                factors=[2 if s in RAW else 1 for s in steps],
                source_worlds=world_size(source), target_worlds=capacity if complete else 0,
                complete=complete, forward=sorted(forward), reverse=sorted(reverse))


def replay_graphs(records, routes):
    stats = dict(profiles=0, completed_targets=0, forward_pairs=0)
    cases = ((r, source) for r in routes for source in fixtures(r['source']))
    for observed,(r,source) in zip(records,cases,strict=True):
        built = build_route(r['id'],source)
        target = built.target
        assert observed['route'] == r['id'] and observed['source'] == data(source)
        assert observed['bound'] == target.threshold and observed['factors'] == [1]*len(r['steps'])
        (orders,), undirected, directed = observed['shape']
        tape = [tuple(e) for e in (directed if target.arcs else undirected)]
        assert orders[int(target.arcs)] == target.graph.nvertices and tuple(sorted(tape)) == target.graph.edges
        edge_order = {edge:i for i,edge in enumerate(tape)}
        slots = [edge_order[e] for e in target.graph.edges] if target.arcs else range(target.slots)
        originals = {code(source,w):w for w in words(source)}
        assert sorted(i for i,_,_ in observed['forward']) == sorted(originals)
        images = set()
        for original, bitmap, restored in observed['forward']:
            assert original == restored and len(bitmap) == target.slots and all(type(b) is bool for b in bitmap)
            image = tuple(bitmap[i] for i in slots)
            assert target.accepts(image) and image not in images
            assert built.encode(originals[original]) == image and built.decode(image) == originals[original]
            images.add(image)
        if oracle_work(target,40_000) <= 40_000:
            assert images == target_census(target,independent=True)
            stats['completed_targets'] += 1
        stats['profiles'] += 1
        stats['forward_pairs'] += len(images)
    return stats


def main():
    memory = limit_memory(1450)
    definitions, catalogue = registry(), route_registry()
    module, (ordinary,graph,counted,direct), names, ids = generate(definitions,catalogue)
    exact_routes = selected(definitions,catalogue)
    counted_routes = selected(definitions,catalogue,counted=True)
    audited = [*BRIDGES,*BOUNDS,*(f'NPFormal.{NAMESPACE}.{name}{suffix}' for name in names
                                  for suffix in ('','_factor','_witnesses'))]
    imports = (f'import {NAMESPACE}\n' + ''.join(f'import {name}\n' for name in PROBE_IMPORTS) +
               SAT_SOURCE + PROBES.replace('NPFormal.RegisteredCoverageDeletion', f'NPFormal.{NAMESPACE}') +
               fixture_definitions())
    local = ('graph_deletion','triples','color_tables','maxsat','steiner','cuts','quadratic','pseudo_boolean',
             'set_cover_ilp','dominating_set','exact_one_reverse','nae_reverse')
    entries = {row['id']:row for row in definitions['implementations']}

    def direct_profiles():
        for key,(domain,*_) in STEPS.items():
            entry = entries[key]
            for p in fixtures(domain,True):
                built = build_reduction(key,p)
                assert evaluate_formula(formula_spec(entry),entry,p) == predict_parameters(entry,p) == built.target.parameters
                yield inventory(key,built,[key])

    def route_profiles(rows, uniform=False):
        for row in rows:
            for p in fixtures(row['source']):
                built = build_route(row['id'],p)
                record = inventory(row['id'],built,row['steps'],uniform)
                if uniform and world_size(p) == 1 and p.accepts(()):
                    assert record['complete'] and len(record['reverse']) == 2
                yield record

    with checked_build(
        ROOT, modules=(*IMPORTS,*PROBE_IMPORTS), local_roots=(HERE,*(ROOT/'research'/p for p in local)),
        inputs=('research/set_matching/registered_routes.py','research/set_matching/verify_registered_routes.py',
                'research/graph_deletion/verify_registered_routes.py','transforms/set_matching.py',
                'families/set_matching.py','encodings/set_matching_sizes.py','encodings/set_cnf.py'),
        receipts=('results/graph-deletion-registered-routes-lean.json',),
        namespace=NAMESPACE, generated=module, declarations=audited,
    ) as (replay, metadata):
        def replay_groups(calls):
            for first in range(0,len(calls),6):
                group = ['  let finite := finiteSamples.toOption.getD []',
                         '  let binary := binarySamples.toOption.getD []', *calls[first:first+6]]
                yield from replay(imports,group,len(group))

        stats = dict(
            direct=summarize(replay_groups(direct),direct_profiles()),
            exact=summarize(replay_groups(ordinary),route_profiles(r for r in exact_routes if r['target'] not in TARGETS)),
            graph_exact=replay_graphs(replay_groups(graph),(r for r in exact_routes if r['target'] in TARGETS)),
            factor_two=summarize(replay_groups(counted),route_profiles(counted_routes,True)),
        )
    report = dict(successful=True,routes=ids,route_steps={r['id']:r['steps'] for r in exact_routes},
                  counted_routes=[r['id'] for r in counted_routes],
                  counted_steps={r['id']:r['steps'] for r in counted_routes},replay=stats,
                  memory=memory,peak_job_commit_bytes=peak_memory(),**metadata)
    (ROOT/'results/matching-registered-routes-lean.json').write_text(
        json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(stats,flush=True)


if __name__ == '__main__':
    main()
