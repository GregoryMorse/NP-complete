"""Verify the remaining ranked constant-factor routes with exact prefixes."""

from collections import Counter
from itertools import permutations
import json
from pathlib import Path

from np.lab import models, oracle_models
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor, decode_with_tag, encode_with_tag, has_tagged_witnesses, recover_count
from np.registry import registry
from np.research.hamiltonian_ports.verify_registered_sat_suffixes import LOCAL
from np.research.lean_checked_replay import checked_build
from np.routing import build_route, route_registry

from . import ranked_counted_routes as recipes


ROOT = Path(__file__).resolve().parents[1]
RECEIPT = 'results/ranked-counted-routes-lean.json'
INPUTS = ('research/ranked_counted_routes.py','research/verify_ranked_counted_routes.py','registry.py',
          'routing.py','reductions.py','routes.json','reductions.json')
DEPENDENCIES = (
    'results/tsp-registered-routes-lean.json','results/steiner-cnf-outgoing-lean.json',
    'results/raw-coloring-cnf-lean.json','results/maxsat-cnf-outgoing-lean.json',
    'results/hamiltonian-path-verifier-lean.json','results/matching-ilp-lean.json',
    'results/clique-partition-binary-cnf-lean.json','results/long-walk-registered-routes-lean.json',
    'results/sat-palette-count-routes-lean.json','results/nae-positive-routes-lean.json',
)


def orbit(word, factor):
    if factor==2:
        return {word,tuple(not bit for bit in word)}
    assert factor==6
    return {tuple(palette[c] for c in word) for palette in permutations(range(3))}


def check(row, p, observed, report):
    built = build_route(row['id'],p)
    factor = count_factor(built)
    originals = set(oracle_models(p))
    expected = [factor if step in recipes.RAW_SUFFIXES else 1 for step in row['steps']]
    assert factor==row['count_factor'] and factor>1
    assert observed==dict(route=row['id'],factors=expected,originals=len(originals),
                          tags=factor,inverses=True)
    images = set()
    for w in originals:
        lifts = orbit(built.encode(w),factor)
        assert len(lifts)==factor and images.isdisjoint(lifts)
        assert all(built.target.accepts(lift) and built.decode(lift)==w for lift in lifts)
        if has_tagged_witnesses(built):
            checked = set()
            for tag in range(factor):
                lift = encode_with_tag(built,w,tag)
                assert decode_with_tag(built,lift)==(w,tag)
                checked.add(lift)
            assert checked==lifts
        images.update(lifts)
    assert recover_count(built,len(images))==len(originals)
    if originals:
        assert len(images)>len(originals)
    q = built.target.parameters
    if q.get('witness_bits',13)<=12 or q.get('n_v',11)<=10:
        assert set(models(built.target))==images
        report['complete'] += 1
    report['profiles'] += 1
    report['strict_pairs'] += len(images)
    report['positive' if originals else 'negative'] += 1
    report[f'factor_{factor}_profiles'] += 1


def main():
    memory = limit_memory(1450)
    data,catalogue = registry(),route_registry()
    routes = recipes.selected(data,catalogue)
    program,(prelude,calls),names,ids = recipes.generate(data,catalogue)
    declarations = [f'NPFormal.{recipes.NAMESPACE}.{name}{tail}' for name in names
                    for tail in ('','_factor','_witnesses')]
    report = Counter()
    with checked_build(
        ROOT, modules=recipes.IMPORTS, inputs=INPUTS, receipts=DEPENDENCIES,
        local_roots=(ROOT/'research',*(ROOT/'research'/name for name in (
            *LOCAL,'hamiltonian_ports','clique_partitions','exact_cover_columns/formal','long_walks','tsp'))),
        namespace=recipes.NAMESPACE, generated=program, declarations=declarations,
    ) as (run, metadata):
        for offset in range(0,len(calls),3):
            cases = ((r,p) for r in routes[offset:offset+3] for p in recipes.fixtures(r['source']))
            for seen,(row,p) in zip(run(prelude,calls[offset:offset+3],3),cases,strict=True):
                check(row,p,seen,report)
    result = dict(successful=True,routes=ids,route_steps={r['id']:r['steps'] for r in routes},
                  factors={r['id']:r['count_factor'] for r in routes},memory=memory,
                  peak_job_commit_bytes=peak_memory(),replay=dict(report),**metadata)
    (ROOT/RECEIPT).write_text(json.dumps(result,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(result['replay'],flush=True)


if __name__=='__main__':
    main()
