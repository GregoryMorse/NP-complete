"""Replay the SAT and normalized-coloring clique partition adapters."""

import json
from itertools import product
from pathlib import Path

from np.encodings.normalization import normalized_clauses
from np.families.coloring import coloring_models
from np.families.partitions import CliquePartition, models as partitions
from np.formulas import evaluate_formula, formula_spec, predict_parameters
from np.model import CNF
from np.optimality.memory import limit_memory, peak_memory
from np.registry import build_reduction, registry
from np.research.color_tables.verify_registered_sat_palette import color_packet
from np.research.graph_deletion.verify_registered_routes import data as deletion_packet, summarize
from np.research.hamiltonian_ports import verify_registered_sat_ports as ports
from np.research.hamiltonian_ports.verify_registered_sat_suffixes import LOCAL
from np.research.lean_checked_replay import checked_build
from np.research.set_matching.verify_registered_routes import code, words
from np.routing import build_route, route_registry
from np.transforms.coloring import palette_construction

from . import registered_routes as recipes


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RECEIPT = 'results/clique-partitions-lean.json'
BRIDGES = tuple('NPFormal.'+name for name in (
    'CliquePartitionWords.growth_stepwise','CliquePartitionWords.growth_label','CliquePartitionWords.growth_unique',
    'CliquePartitionWords.proper_complement','CliquePartitionWords.compatible_complement',
    'CliquePartitionWords.fromColoring','CliquePartitionWords.toColoring',
    'PartitionNormalize.preserves','PartitionNormalize.normalize',
    'MatchingPartitions.prepend_growth','MatchingPartitions.removeHead','MatchingPartitions.pairCodec',
    'MatchingPartitions.witnesses','SatCliquePartitions.paletteComplement',
    'SatCliquePartitions.fromThreeColoring','SatCliquePartitions.sat','SatCliquePartitions.three',
))
BOUNDS = tuple('NPFormal.CliquePartitionCosts.'+name for name in (
    'listed_edges','complement_sizes','matching_edge_count','matching_degree','degree_one_capacity',
    'edge_capacity','exact_edge_minimum','strict_edge_minimum','exact_degree_one_minimum',
    'strict_degree_one_minimum','strict_witnesses','decision_attained',
))
DOMAIN_BOUNDS = tuple('NPFormal.PartitionDomains.'+name for name in (
    'in_domain','fits','bits_minimal','bitCodec','realize_label','complete_row_minimum',
))
NATIVE_CAP = 18


def graph_packet(p):
    bound = p.threshold if isinstance(p,CliquePartition) else p.colors
    return dict(n=p.graph.nvertices,bound=bound,edges=list(map(list,p.graph.edges)))


def accepted(p):
    return set(partitions(p)) if isinstance(p,CliquePartition) else set(coloring_models(p))


def capacity(p):
    q = graph_packet(p)
    return min(q['n'],max(0,q['bound']))**q['n']


def direct_complement(entry, source):
    key = entry['id']
    built = build_reduction(key,source)
    target = built.target
    assert predict_parameters(entry,source) == evaluate_formula(formula_spec(entry),entry,source) == target.parameters
    original, found = accepted(source), accepted(target)
    assert found == {built.encode(w) for w in original}
    assert original == {built.decode(w) for w in found}
    assert all(built.decode(built.encode(w)) == w for w in original)
    assert all(built.encode(built.decode(w)) == w for w in found)
    forward = [[list(w),list(built.encode(w)),list(w)] for w in original]
    reverse = [[list(w),list(built.decode(w)),list(w)] for w in found]
    return dict(route=key,source=graph_packet(source),target=graph_packet(target),factors=[1],
                source_worlds=capacity(source),target_worlds=capacity(target),
                complete=True,forward=sorted(forward),reverse=sorted(reverse))


def expected_shape(p, mode):
    rows = normalized_clauses(p)
    if () in rows:
        return (0,0,-1),rows
    if not rows and (p.nvars == 0 or mode == 'matching'):
        return (2*p.nvars,p.nvars,2*p.nvars),rows
    g,_,_ = palette_construction(CNF(p.nvars,rows))
    n = g.nvertices
    return (n,n*(n-1)//2-len(g.edges),3),rows


def replay_clique(row, source, observed, entries, stats, direct=False):
    steps = row['steps']
    clause_input = source
    for step in steps[:-1]:
        clause_input = build_reduction(step,clause_input).target
    entry = entries[steps[-1]]
    shape, rows = expected_shape(clause_input,entry['options']['free_encoding'])
    assert observed['route'] == row['id'] and observed['factors'] == [1]*len(steps)
    if steps[0].startswith('GD03-'):
        assert observed['source'] == deletion_packet(source)
    else:
        assert observed['source'] == color_packet(source)
    assert observed['cnf'] == color_packet(clause_input)
    assert observed['normalized'] == {'n':clause_input.nvars,'clauses':list(map(list,rows))}
    assert (observed['n'],observed['m'],observed['bound']) == shape
    stat_parameters = evaluate_formula(formula_spec(entry),entry,clause_input)
    assert shape == tuple(stat_parameters[k] for k in ('n_v','m_e','k'))
    stats['profiles'] += 1
    n = shape[0]
    if n > recipes.EDGE_CAP:
        assert observed['edges'] is None and not observed['witnesses']
        stats['size_only'] += 1
        return
    built = build_reduction(row['id'],source) if direct else build_route(row['id'],source)
    target = built.target
    assert target.parameters == stat_parameters
    assert sorted(map(tuple,observed['edges'])) == list(target.graph.edges)
    originals = words(source)
    image = {built.encode(w):w for w in originals}
    assert len(image) == len(originals)
    assert all(target.accepts(v) and built.decode(v) == w for v,w in image.items())
    stats['python_pairs'] += len(image)
    if n<=recipes.WORD_CAP:
        found = [[code(source,w),list(v),code(source,w)] for v,w in image.items()]
        assert sorted(observed['witnesses']) == sorted(found)
        stats['lean_pairs'] += len(found)
    else:
        assert not observed['witnesses']
    if n<=NATIVE_CAP:
        assert accepted(target) == set(image)
        stats['complete'] += 1
        stats['complete_yes' if image else 'complete_no'] += 1


def route_examples(row):
    if row['steps'][0].startswith('GD03-'):
        return recipes.deletion.graph_samples(row['source'])
    cases = recipes.prior.route_samples(row) if row['source'] == recipes.matching.THRESHOLD else None
    return ports.samples(row) if cases is None else cases


def replay_bounds(run, prelude):
    domain_sizes = [0,1,2,3,4,5,7,8,9,15,16,17]
    orders = list(range(7))
    calls = [f'  PartitionProbes.binaryRows {domain_sizes}', f'  PartitionProbes.strictMatchings {orders}']
    records = iter(run(prelude,calls,len(calls)))
    bits_checked = 0
    for d in domain_sizes:
        width = (d-1).bit_length() if d else 0
        words = [[[bool(i & (1 << j)) for j in range(width)],i] for i in range(d)]
        assert next(records) == dict(labels=d,bits=width,words=words)
        bits_checked += len(words)
    tags_checked = 0
    for n in orders:
        exact = build_reduction('CP01-sat-matching',CNF(n,()))
        tagged = build_reduction('CP01-sat-matching',CNF(n+1,()))
        source = set(product((False,True),repeat=n))
        exact_words, tagged_words = accepted(exact.target), accepted(tagged.target)
        assert len(exact_words) == len(source)
        assert len(tagged_words) == 2*len(source) > len(exact_words)
        assert {exact.decode(w) for w in exact_words} == source
        expected = [[list(w),int(t),list(tagged.encode((t,*w)))] for w in source for t in (False,True)]
        assert {tuple(word) for _,_,word in expected} == tagged_words
        assert all(tagged.decode(tuple(word)) == (bool(t),*w) for w,t,word in expected)
        row = next(records)
        assert row['instance'] == graph_packet(tagged.target)
        assert sorted(row['words']) == sorted(expected)
        tags_checked += len(expected)
    assert next(records,None) is None
    return dict(binary_profiles=len(domain_sizes),binary_words=bits_checked,
                strict_profiles=len(orders),strict_words=tags_checked)


def main():
    memory = limit_memory(1450)
    definitions, catalogue = registry(), route_registry()
    routes = recipes.selected(definitions,catalogue)
    module, (prelude,calls), names, ids = recipes.generate(definitions,catalogue)
    declarations = [*BRIDGES,*BOUNDS,*DOMAIN_BOUNDS,*(f'NPFormal.{recipes.NAMESPACE}.{name}{tail}'
                                      for name in names for tail in ('','_factor','_witnesses','_prefix'))]
    direct, complement = recipes.direct_calls()
    entries = {row['id']:row for row in definitions['implementations']}
    base = dict(profiles=0,complete=0,complete_yes=0,complete_no=0,size_only=0,lean_pairs=0,python_pairs=0)
    with checked_build(
        ROOT, modules=(*recipes.IMPORTS,*recipes.PROBE_IMPORTS),
        local_roots=(HERE,*(ROOT/'research'/p for p in ('hamiltonian_ports',*LOCAL))),
        inputs=('research/clique_partitions/registered_routes.py','research/clique_partitions/verify.py',
                'research/graph_deletion/registered_routes.py','research/graph_deletion/verify_registered_routes.py',
                'encodings/normalization.py','encodings/partition_sizes.py','families/partitions.py',
                'families/coloring.py','transforms/partitions.py','transforms/coloring.py'),
        receipts=('results/matching-ilp-lean.json','results/sat-palette-layout-lean.json'),
        namespace=recipes.NAMESPACE, generated=module, declarations=declarations,
    ) as (run, metadata):
        bounds_stats = replay_bounds(run,prelude)

        def replay(calls,batch=3):
            for start in range(0,len(calls),batch):
                group = ['  let finite := finiteSamples.toOption.getD []',
                         '  let binary := binarySamples.toOption.getD []', *calls[start:start+batch]]
                yield from run(prelude,group,len(group))

        direct_stats, route_stats = base.copy(),base.copy()
        direct_inputs = ((dict(id=key,steps=[key]),p) for key,(domain,*_) in recipes.STEPS.items()
                         for p in recipes.sat_fixtures(domain))
        for observed,(row,p) in zip(replay(direct,1),direct_inputs,strict=True):
            replay_clique(row,p,observed,entries,direct_stats,direct=True)
        complements = summarize(replay(complement,1),
            (direct_complement(entries[key],p) for key,(domain,*_) in recipes.COMPLEMENTS.items()
             for p in recipes.graph_fixtures(domain)))
        route_inputs = ((row,p) for row in routes for p in route_examples(row))
        for observed,(row,p) in zip(replay(calls),route_inputs,strict=True):
            replay_clique(row,p,observed,entries,route_stats)
        assert all(stats[k]>0 for stats in (direct_stats,route_stats) for k in ('complete_yes','complete_no','lean_pairs'))
    report = dict(successful=True,routes=ids,route_steps={r['id']:r['steps'] for r in routes}, memory=memory,
                  peak_job_commit_bytes=peak_memory(),direct_variants=[*recipes.STEPS,*recipes.COMPLEMENTS],
                  replay=dict(direct=direct_stats,complements=complements,routes=route_stats,bounds=bounds_stats),
                  limits=dict(edge_order=recipes.EDGE_CAP,witness_order=recipes.WORD_CAP,native_order=NATIVE_CAP),
                  **metadata)
    (ROOT/RECEIPT).write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(report['replay'],flush=True)


if __name__ == '__main__':
    main()
