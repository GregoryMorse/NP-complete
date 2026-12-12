"""Check the live and edgeless layouts of the registered Longest Walk compilers."""

from itertools import combinations
import json
from pathlib import Path

from np.families.walks import LongestWalk
from np.formulas import evaluate_formula, formula_spec, predict_parameters
from np.graphs import Graph
from np.lab import models, oracle_models
from np.optimality.memory import limit_memory, peak_memory
from np.registry import build_reduction, registry
from np.research.clique_partitions.verify_partition_cnf import image
from np.research.hamiltonian_ports.verify_registered_sat_suffixes import LOCAL
from np.research.lean_checked_replay import checked_build


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RECEIPT = 'results/long-walk-cnf-live-lean.json'
NAMESPACE = 'AuditedWalkCNF'
RENDER = 'WalkCNFProbes'
BRIDGES = tuple('NPFormal.'+name for name in (
    'WalkPadding.codec','WalkPadding.terminal_iff','WalkWords.sourcePath','WalkWords.sourceCycle',
    'WalkWords.pad_rules','WalkWords.padded','WalkDomains.domainCodec','WalkDomains.onehot',
    'WalkClauseSemantics.check','WalkLiveCNF.codec','WalkLiveCNF.reduction','WalkLiveCNF.literal_sizes',
    'WalkWidth.narrow','WalkWidth.three','WalkSingletonCNF.exact','WalkSingletonCNF.exactThree',
    'WalkSingletonCNF.rank_bit',
))
MINIMA = tuple('NPFormal.'+name for name in (
    'WalkOneHotCost.small_equal','WalkOneHotCost.width_forces_compact',
    'WalkOneHotCost.width_admissible_small_minimum','WalkOneHotCost.width_admissible_large_frontier',
    'WalkSingletonCNF.exact_minimum',
))
INPUTS = (
    'research/long_walks/verify_walk_live.py','research/clique_partitions/verify_partition_cnf.py',
    'encodings/walk_cnf.py','encodings/walk_sizes.py',
    'encodings/exact_one.py','encodings/recipe_sizes.py','encodings/binary_domains.py','circuits.py',
    'families/walks.py','families/independent_sets.py','lab.py','solvers.py','graphs.py','formulas.py','reductions.json',
)
OPTIONS = {(False,'direct'),(False,'compact'),(True,'compact')}


def entries(data):
    result = [r for r in data['implementations'] if r['function']=='longest_walk_to_cnf']
    for source in ('longest-path','longest-cycle'):
        rows = [r for r in result if r['source']==source]
        assert len(rows)==len(OPTIONS)
        assert {(r['options']['width_three'],r['options']['domain_encoding']) for r in rows}==OPTIONS
        assert all(r['counting']=='bijective' and r['target']==('3sat' if r['options']['width_three'] else 'sat') for r in rows)
    assert len(result)==2*len(OPTIONS)
    return result


def live_fixture(p):
    """Independent component inventory for the concrete branch fixtures."""
    g = p.graph
    if not g.edges or p.minimum>g.nvertices or g.nvertices<2:
        return False
    unused = set(range(g.nvertices))
    max_order = 0
    has_cycle = False
    while unused:
        seed = min(unused)
        team = {seed}
        stack = [seed]
        while stack:
            v = stack.pop()
            for u in g.adjacency[v]:
                if u not in team:
                    team.add(u)
                    stack.append(u)
        unused.difference_update(team)
        max_order = max(max_order,len(team))
        has_cycle |= sum(a in team and b in team for a,b in g.edges)>=len(team)
    return max_order>=p.minimum and (not p.cyclic or has_cycle)


def samples(source):
    for n in range(2,9):
        possible = tuple(combinations(range(n),2))
        if n<=3:
            layouts = [tuple(e for j,e in enumerate(possible) if mask & (1<<j)) for mask in range(1<<len(possible))]
        else:
            line = tuple((i,i+1) for i in range(n-1))
            triangle = ((0,1),(0,2),(1,2))
            layouts = [line,line+((0,n-1),),possible,triangle,triangle+((n-2,n-1),)]
        for es in layouts:
            g = Graph(n,es,False)
            for bound in dict.fromkeys((-3,0,1,2,3,n-1,n,n+1)):
                p = LongestWalk(g,bound,source)
                if live_fixture(p):
                    yield p


def sizes(p, narrow, compact):
    n = p.graph.nvertices
    l = p.minimum
    choose = n*(n-1)//2
    cols = clauses = occurrences = 0
    w = 0
    for d,count in ((n,l),(n+1,n-l)):
        if not count:
            continue
        cols += count*d
        if (narrow or compact) and d>=4:
            cols += count*(d-3)
            clauses += count*(4*d-8)
            occurrences += count*(9*d-18)
            w = max(w,3)
        else:
            clauses += count*(1+d*(d-1)//2)
            occurrences += count*d*d
            w = max(w,d)
    gaps = max(n-l-1,0)
    incompatible = n*(n-1)-2*len(p.graph.edges)
    binary = gaps+n*choose+(n-1)*incompatible
    terminal = n-max(2 if p.cyclic else 1,l-1)
    guarded = choose
    if p.cyclic:
        binary += (n-1)*choose
        guarded += incompatible
    return (cols,clauses+binary+terminal*guarded,occurrences+2*binary+(3*terminal-1)*guarded,
            max(w,3 if terminal>1 else 2))


def mask(p):
    es = set(p.graph.edges)
    return sum(1<<i for i,e in enumerate(combinations(range(p.graph.nvertices),2)) if e in es)


def truefalse(flag):
    return str(flag).lower()


def check(entry, p, observed, stats, *, complete):
    built = build_reduction(entry['id'],p)
    f = built.target
    assert observed['id']==entry['id'] and observed['n']==p.graph.nvertices
    assert observed['body']['target']==dict(n=f.nvars,clauses=list(map(list,f.clauses)))
    assert evaluate_formula(formula_spec(entry),entry,p)==predict_parameters(entry,p)==f.parameters
    if p.graph.edges:
        opts = entry['options']
        assert sizes(p,opts['width_three'],opts['domain_encoding']=='compact')==tuple(f.parameters[k] for k in ('n','m','L','k'))
    stats['profiles'] += 1
    if not complete:
        assert not observed['body']['witnesses']
        stats['size_only'] += 1
        return
    source = set(oracle_models(p)) if p.graph.edges else {(v,) for v in range(p.graph.nvertices)}
    mapped = image(built,source)
    census = set(models(f))
    assert census==set(mapped.values()) and all(built.encode(built.decode(w))==w for w in census)
    assert sorted(observed['body']['witnesses'])==sorted([list(w),list(out),list(w)] for w,out in mapped.items())
    stats['complete'] += 1
    stats['pairs'] += len(source)
    stats['positive' if source else 'negative'] += 1


def main():
    memory = limit_memory(1450)
    data = registry()
    selected = entries(data)
    module = f'import {RENDER}\nnamespace {NAMESPACE}\nend {NAMESPACE}\n'
    prelude = f'import {NAMESPACE}\nopen NPFormal\n'
    baseline = dict(profiles=0,complete=0,size_only=0,pairs=0,positive=0,negative=0)
    live = baseline.copy()
    sparse = baseline.copy()
    with checked_build(
        ROOT, modules=(RENDER,),
        local_roots=(HERE,*(ROOT/'research'/p for p in (*LOCAL,'hamiltonian_ports','exact_cover_columns/formal'))),
        inputs=INPUTS, receipts=(), namespace=NAMESPACE, generated=module,
        declarations=BRIDGES+MINIMA,
    ) as (run, metadata):
        for entry in selected:
            id_ = entry['id']
            opts = entry['options']
            compact = opts['domain_encoding']=='compact'
            narrow = opts['width_three']
            cases = list(samples(entry['source']))
            for i in range(0,len(cases),12):
                batch = cases[i:i+12]
                calls = [f'  {RENDER}.live "{id_}" {truefalse(p.cyclic)} {truefalse(narrow)} {truefalse(compact)} '
                         f'{p.graph.nvertices} {mask(p)} {max(0,p.threshold)} (by decide) (by decide)' for p in batch]
                for seen,p in zip(run(prelude,calls,12),batch,strict=True):
                    assert seen['mask']==mask(p) and seen['minimum']==max(0,p.threshold)
                    check(entry,p,seen,live,complete=p.graph.nvertices<=4)
            if entry['source']=='longest-path':
                orders = [1,2,3,4,5,7,8,9,16,19,32,65,129]
                cases = [LongestWalk(Graph(n,(),False),-1) for n in orders]
                calls = [f'  {RENDER}.sparse "{id_}" {n} {truefalse(narrow)} (by decide)' for n in orders]
                for seen,p in zip(run(prelude,calls,12),cases,strict=True):
                    check(entry,p,seen,sparse,complete=True)
    result = dict(successful=True,direct_variants=[r['id'] for r in selected],
                  replay=dict(live=live,edgeless=sparse),memory=memory,peak_job_commit_bytes=peak_memory(),**metadata)
    (ROOT/RECEIPT).write_text(json.dumps(result,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(result['replay'],flush=True)


if __name__=='__main__':
    main()
