"""Verify the weighted Steiner SAT and 3-SAT compilers and outgoing routes."""

from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path

from np.formal.check_numeric_routes import data as cnf_data
from np.formulas import evaluate_formula, formula_spec, predict_parameters
from np.lab import models
from np.model import CNF
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor
from np.registry import build_reduction, registry
from np.research.clique_partitions.verify_partition_cnf import image
from np.research.hamiltonian_ports.verify_registered_sat_suffixes import LOCAL
from np.research.lean_checked_replay import checked_build
from np.routing import build_route, route_registry

from . import outgoing_routes as recipes


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RECEIPT = 'results/steiner-cnf-outgoing-lean.json'
BRIDGES = tuple('NPFormal.'+term for term in (
    'OrderedEdgeConnectivity.labels_correct','ForestAccounting.tree_census','WeightedSteiner.shape',
    'WeightedSteiner.terminalCheck_valid','SteinerFrontier.active_neighbors','SteinerFrontier.reaches_active',
    'SteinerActivation.roots_least','SteinerReachTape.run_old','SteinerTopology.semantics','WordEquality.compare_valid',
    'SteinerArithmetic.census_valid','SteinerArithmetic.cost_valid','SteinerCNF.live_valid','SteinerCNF.live_bounded',
    'SteinerCNF.no_edges','SteinerCNF.compile','SteinerCNF.sat','SteinerCNF.three','SteinerCNFProbes.checked_iff',
))
INPUTS = (
    'research/steiner/outgoing_routes.py','research/steiner/verify_outgoing.py','families/steiner.py',
    'encodings/functional.py','circuits.py','formulas.py','reduction_formulas.json','encodings/full_adder.py',
    'formal/generate_numeric_routes.py','registry.py','routing.py','reductions.py','routes.json','reductions.json',
)


def direct_cases():
    make = recipes.instance
    yield make(0)
    yield make(1,terminals=(0,))
    yield make(3,terminals=(0,2))
    for terminals in ((),(0,),(1,),(0,1)):
        for weight,budget in ((0,0),(1,0),(1,1)):
            yield make(2,((0,1),),terminals,(weight,),budget)
    for edges,terminals,weights in (
        (((0,1),),(0,2),(0,)),
        (((0,1),(1,2)),(0,2),(0,1)),
        (((0,1),(0,2),(1,2)),(),(0,0,0)),
        (((0,1),(0,2),(1,2)),(0,1,2),(0,2,1)),
        (((0,3),(1,2)),(),(0,0)),
        (((0,1),(0,2),(0,3),(0,4)),(1,4),(1,2,3,4)),
    ):
        for budget in sorted({0,max(0,sum(weights)-1),sum(weights)}):
            yield make(max(max(e) for e in edges)+1 if terminals!=(0,2) else 3,
                       edges,terminals,weights,budget)
    big = (1 << 127)+1
    yield make(2,((0,1),),(0,1),(big,),big-1,128)
    yield make(2,((0,1),),(0,1),(big,),big,128)


def packet(p):
    return dict(n=p.graph.nvertices,edges=list(map(list,p.graph.edges)),terminals=list(p.terminals),
                weights=list(p.weights),budget=p.budget,weight_bits=p.weight_bits,budget_bits=p.budget_bits)


def source_words(p):
    return {w for w in product((False,True),repeat=len(p.weights)) if p.accepts(w)}


def pin_words(p, built):
    target = built.target
    e = len(p.weights)
    if not target.nvars:
        return set(models(target))
    found = set()
    for bits in product((False,True),repeat=e):
        units = tuple((i+1 if on else -i-1,) for i,on in enumerate(bits))
        found.update(models(CNF(target.nvars,target.clauses+units)))
    return found


def check_direct(entry, p, observed, report):
    built = build_reduction(entry['id'],p)
    formula = built.target
    assert observed['id']==entry['id'] and observed['source']==packet(p)
    assert observed['target']==cnf_data(formula) and count_factor(built)==1
    assert evaluate_formula(formula_spec(entry),entry,p)==predict_parameters(entry,p)==formula.parameters
    originals = source_words(p)
    found = image(built,originals)
    if p.weight_bits<=3:
        complete = pin_words(p,built)
        assert complete==set(found.values())
        assert all(built.encode(built.decode(y))==y for y in complete)
        report['complete'] += 1
    assert sorted(observed['witnesses'])==sorted([list(w),list(out),list(w)] for w,out in found.items())
    report['profiles'] += 1
    report['pairs'] += len(found)
    report['positive' if originals else 'negative'] += 1
    report['clauses_compared'] += len(formula.clauses)
    report['small_constant' if not p.weights else 'live' if formula.nvars else 'disconnected_terminals'] += 1


def check_route(row, p, observed, report):
    built = build_route(row['id'],p)
    assert observed['id']==row['id'] and observed['source']==packet(p)
    assert observed['factors']==[1]*len(row['steps']) and count_factor(built)==1
    originals = source_words(p)
    assert sorted(observed['inverse'])==sorted([list(w),list(w)] for w in originals)
    found = image(built,originals)
    q = built.target.parameters
    if q.get('witness_bits',13)<=12 or q.get('n_v',7)<=6:
        complete = set(models(built.target))
        assert complete==set(found.values())
        assert all(built.encode(built.decode(y))==y for y in complete)
        report['complete'] += 1
    report['profiles'] += 1
    report['pairs'] += len(found)
    report['positive' if originals else 'negative'] += 1


def main():
    memory = limit_memory(1450)
    data,catalogue = registry(),route_registry()
    routes = recipes.selected(data,catalogue)
    program,(prelude,calls),names,ids = recipes.generate(data,catalogue)
    entries = {row['id']:row for row in data['implementations']}
    declarations = [*BRIDGES,*(f'NPFormal.{recipes.NAMESPACE}.{name}{tail}' for name in names
                              for tail in ('','_factor','_witnesses'))]
    direct, composed = Counter(), Counter()
    with checked_build(
        ROOT, modules=recipes.IMPORTS,
        local_roots=(HERE,*(ROOT/'research'/name for name in (*LOCAL,'hamiltonian_ports','clique_partitions',
                                                             'exact_cover_columns/formal','long_walks','tsp'))),
        inputs=INPUTS, receipts=('results/steiner-routes-lean.json','results/raw-coloring-cnf-lean.json'),
        namespace=recipes.NAMESPACE, generated=program, declarations=declarations,
    ) as (run, metadata):
        fixture = list(direct_cases())
        for identifier,(_,target,*_) in recipes.STEPS.items():
            for offset in range(0,len(fixture),4):
                group = fixture[offset:offset+4]
                narrow = str(target=='3sat').lower()
                direct_calls = [f'  {recipes.PROBE}.replay "{identifier}" {narrow} {recipes.lean_instance(p)}'
                                for p in group]
                for seen,p in zip(run(prelude,direct_calls,4),group,strict=True):
                    check_direct(entries[identifier],p,seen,direct)
        for offset in range(0,len(calls),3):
            cases = ((r,p) for r in routes[offset:offset+3] for p in recipes.fixtures())
            for seen,(row,p) in zip(run(prelude,calls[offset:offset+3],3),cases,strict=True):
                check_route(row,p,seen,composed)
    result = dict(successful=True,routes=ids,route_steps={r['id']:r['steps'] for r in routes},
                  direct_variants=list(recipes.STEPS),memory=memory,peak_job_commit_bytes=peak_memory(),
                  replay=dict(direct=dict(direct),routes=dict(composed)),**metadata)
    (ROOT/RECEIPT).write_text(json.dumps(result,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(result['replay'],flush=True)


if __name__=='__main__':
    main()
