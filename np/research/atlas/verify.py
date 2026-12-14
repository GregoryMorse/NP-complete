"""Rebuild the focused proof audit and compare actual route lists and Pareto sets."""
from collections import Counter, defaultdict
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import json

from np.atlas.build import smaller_cases
from np.families.boolean import TripleFormula
from np.families.models import Coloring, STPath
from np.families.set_matching import ThreeMatching, PerfectThreeMatching
from np.graphs import Graph
from np.lab import oracle_models
from np.model import CNF
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor
from np.registry import registry
from np.research.atlas import portfolio, raw
from np.research.lean_checked_replay import checked_build
from np.routing import build_path, certified_primitive
from np.testing.fixtures import boundary_examples, encode_instance

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RECEIPT = 'results/atlas-routes-lean.json'
MODULE = 'AuditedAtlas'
DECLARATIONS = [
    'NPFormal.'+s for s in (
        'RoutePortfolio.words_iff','RoutePortfolio.frontier_iff','RoutePortfolio.frontier_complete',
        'RoutePortfolio.price_minimum','RoutePortfolio.adaptive_minimum',
        'AtlasIdentity.identity_optimal','AtlasIdentity.three_sat_optimal',
        'no_bool_equiv_raw_three','RawCounts.paired','RawCounts.nae_even',
        'RawCounts.edge_even','RawCounts.odd_readout','RawCounts.phase_test',
        'RawCounts.palette_dvd','RawCounts.palette_divisor','RawCounts.digit_coprime',
        'RawCounts.palette_step','RawCounts.palette_finish')]


def inputs():
    # Fingerprint source data and compilers. Never read a previous proof map as evidence.
    files = [ROOT/'reductions.json',ROOT/'routes.json',ROOT/'ranked_catalog.csv',HERE/'comparisons.csv',
             ROOT/'research/lean_route_build.py',ROOT/'research/graph_deletion/lean_replay.py',
             ROOT/'research/graph_deletion/verify_fan.py',ROOT/'optimality/memory.py',
             ROOT/'testing/fixtures.py',ROOT/'atlas/build.py',ROOT/'atlas/constructions.py',
             ROOT/'research/subset_choices/routes.py',ROOT/'research/bijective_context.py',
             ROOT/'research/circuits/asserted.py', *sorted((ROOT/'fixtures').glob('*.json'))]
    for folder in (ROOT,HERE,ROOT/'transforms',ROOT/'encodings',ROOT/'families'):
        files.extend(sorted(folder.glob('*.py')))
    return [p.relative_to(ROOT).as_posix() for p in files]


def worked(pairs):
    probes = raw.probes()
    result = {s:probes.get((s,2),probes.get((s,3))) for s,t in pairs}
    result.update(smaller_cases())
    result.update({
        '3-coloring':Coloring(Graph(2,(),False),3,kind='3-coloring'),
        'perfect-3-dimensional-matching':PerfectThreeMatching(1,((0,0,0),)),
        '1-in-3sat':TripleFormula(1,()),'nae-3sat':TripleFormula(1,(), 'nae-3sat'),
        '3-dimensional-matching':ThreeMatching((1,1,1),((0,0,0),),0),
        'st-directed-hamiltonian-path':STPath(Graph(2,((0,1),),True),0,1),
        'tsp':boundary_examples(True)['tsp'],
    })
    return result


def census(data,plans):
    stats = Counter()
    sources = [boundary_examples(False),boundary_examples(True),worked(plans)]
    records = []
    for (s,t),paths in plans.items():
        tables = []
        for batch,examples in enumerate(sources):
            p = examples[s]
            words = set(oracle_models(p))
            if batch<2:
                assert len(words)==batch
            costs = []
            for steps in paths:
                cost = portfolio.compile_path(s,t,p,steps,measure=True)
                costs.append(cost)
                stats['priced'] += 1
                if cost[0] > 4_000_000:
                    stats['symbolic_only'] += 1
                    continue
                c = portfolio.compile_path(s,t,p,steps)
                assert c.cost==cost,(s,t,steps,c.cost,cost)
                stats['emitted'] += 1
                r = c.reduction
                for w in words:
                    y = r.encode(w)
                    assert r.target.accepts(y) and r.decode(y)==w,(s,t,steps,w)
                    stats['round_trips'] += 1
                try:
                    ys = set(oracle_models(r.target,max_boolean_bits=8,max_vertices=6,max_color_assignments=256))
                except ValueError:
                    continue
                assert len(ys)==len(words) and all(r.encode(r.decode(y))==y for y in ys)
                stats['target_enumerations'] += 1
            keep = portfolio.frontier(costs)
            assert all(costs[i][0]<=4_000_000 for i in keep),(s,t,keep,costs)
            if len(set(costs[i] for i in keep))>1:
                stats['tradeoff_profiles'] += 1
            tables.append(dict(costs=costs,keep=keep))
        stats['strict_pairs'] += any(len(x['keep'])<len(paths) for x in tables)
        records.append(dict(source=s,target=t,paths=paths,profiles=tables))
    # Verify both boundary identities on the actual registered relations.
    for s in data['frontier']['implemented_problem_ids']:
        for ok,examples in enumerate(sources[:2]):
            p = examples[s]
            r = build_path(s,[],p)
            assert r.target==p and r.source==p and len(list(oracle_models(p)))==ok
            assert all(r.decode(r.encode(w))==w for w in oracle_models(p))
            stats['identities'] += 1
    return records,dict(stats)


def raw_cases(data):
    gaps = raw.classify(data)
    probes = raw.probes()
    examples = defaultdict(dict)
    for r in gaps:
        if 'excluded_count' in r:
            n = r['excluded_count']
            examples[r['source']][str(n)] = encode_instance(probes[r['source'],n])
        else:
            for p in (CNF(0,()),CNF(0,((),))):
                x = build_path('sat',r['sat_prefix'],p)
                assert x.target_id == r['source']
                assert count_factor(x) == r['sat_factor'] == (2 if r['source'] in raw.NAE else 1)
            if r['readout']=='adaptive_palette':
                # Exercise the actual SAT-to-NAE prefix. One isolated vertex
                # realizes the count for a finite test, not a reduction.
                for p in (CNF(0,((),)), CNF(0,()), CNF(1,())):
                    def palette(q):
                        x = build_path('sat',r['sat_prefix'],q)
                        assert x.target_id == r['source'] and count_factor(x)==2
                        return 2*len(list(oracle_models(q)))
                    assert raw.recover_from_palettes(p,palette)==len(list(oracle_models(p)))
    return dict(gaps=gaps,probes=examples,counts=dict(Counter(r['status'] for r in gaps)))


def lean_rows(data,records):
    edges = [r for r in data['implementations'] if certified_primitive(r) and r['source']!=r['target']]
    names = sorted({r[key] for r in edges for key in ('source','target')})
    incoming = defaultdict(list)
    ids = {e['id']:i for i,e in enumerate(edges)}
    for e in edges:
        incoming[names.index(e['target'])].append((names.index(e['source']),ids[e['id']]))
    generated = ('import Portfolio\nimport RawCounts\nimport IdentityCost\n'
                 'open NPFormal.RoutePortfolio\ndef incoming : Incoming\n')
    for t,ins in sorted(incoming.items()):
        generated += f'  | {t} => {ins}\n'
    generated += '  | _ => []\n'
    calls,expected = [],[]
    for row in records:
        s,t = names.index(row['source']),names.index(row['target'])
        base = [p for p in row['paths'] if all(k in ids for k in p)]
        depth = max(2,min(map(len,base)))
        words = sorted([ids[k] for k in p] for p in base if len(p)<=depth)
        prices = [x['costs'] for x in row['profiles']]
        calls.append(f'  IO.println ((words incoming {s} {t} {depth}) ++ ({prices} : List (List Price)).map frontier)')
        expected.append((words,[x['keep'] for x in row['profiles']]))
    return generated,calls,expected


def main():
    if not __debug__:
        raise RuntimeError('Assertions required')
    memory = limit_memory(1650)
    data = registry()
    plans = dict(portfolio.roster(data))
    assert len(plans)==390 and sum(map(len,plans.values()))==2351
    raw_report = raw_cases(data)
    print(raw_report['counts'],flush=True)
    records,stats = census(data,plans)
    print(stats,flush=True)
    generated,calls,expected = lean_rows(data,records)
    (ROOT/'tmp').mkdir(exist_ok=True)
    with checked_build(ROOT,modules=('Portfolio','RawCounts','IdentityCost'),local_roots=(HERE,),
                       inputs=inputs(),receipts=(),namespace=MODULE,generated=generated,
                       declarations=DECLARATIONS) as (replay,metadata):
        for i in range(0,len(calls),65):
            print(f'Lean route and price replay {i+1}–{i+65}',flush=True)
            with redirect_stdout(StringIO()):
                actual = replay('import AuditedAtlas\nopen NPFormal.RoutePortfolio\nset_option maxHeartbeats 6000000',
                                calls[i:i+65],65)
            for result,(paths,fronts) in zip(actual,expected[i:i+65],strict=True):
                assert sorted(result[:-3])==paths and result[-3:]==fronts
    report = dict(successful=True, scope='Exact registered path class and listed alternatives only. '
                  'Lean checks search, frontier and switching laws given exact primitives and prices. '
                  'Python tests supply finite executable correspondence.', memory=memory,
                  peak_job_commit_bytes=peak_memory(),raw=raw_report,plans=records,replay=stats,
                  profile_order=['negative-minimal','positive-minimal','worked'],**metadata)
    (ROOT/RECEIPT).write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(RECEIPT,report['peak_job_commit_bytes'],flush=True)


if __name__ == '__main__':
    main()
