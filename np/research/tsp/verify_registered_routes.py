"""Verify the production T01 clause tapes, witness maps, and registered routes."""

from collections import Counter
from itertools import product
import json

from np.formal.check_numeric_routes import data as cnf_data
from np.formulas import evaluate_formula, formula_spec, predict_parameters
from np.lab import models
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor
from np.registry import build_reduction, registry
from np.research.clique_partitions.verify_partition_cnf import image
from np.research.hamiltonian_ports.verify_registered_sat_suffixes import LOCAL
from np.research.lean_checked_replay import checked_build
from np.research.tsp.verify_tour_decoder import HERE, ROOT
from np.routing import build_route, route_registry
from np.tsp import brute_tours

from . import registered_routes as recipes


RECEIPT = 'results/tsp-registered-routes-lean.json'
BRIDGES = tuple('NPFormal.'+term for term in (
    'TourScriptPrefix.automatic','TourFrontierCircuit.run_values','TourFrontierCircuit.append_values',
    'TourCNF.degrees_valid','TourCNF.topology_valid','TourCNF.live_valid','TourCNF.live_bounded',
    'TourCNF.compile','TourCNF.sat','TourCNF.three',
))
INPUTS = (
    'research/tsp/registered_routes.py','research/tsp/verify_registered_routes.py','tsp.py','tsp_sizes.py',
    'circuits.py','formulas.py','reduction_formulas.json','encodings/full_adder.py',
    'formal/generate_numeric_routes.py','registry.py','routing.py','reductions.py','routes.json','reductions.json',
)


def direct_cases():
    make = recipes.instance
    for n in range(3):
        yield make(n,1,(0,)*(n*(n-1)//2),0),None
    for weights in product((0,1),repeat=3):
        for budget in range(5):
            yield make(3,1,weights,budget),None
    for budget in (0,5,6,12,25):
        yield make(4,2,(2,1,3,0,2,2),budget),None
    for budget in (0,10,15):
        yield make(5,2,tuple(i%4 for i in range(10)),budget),None
    big = (1 << 127)+1
    for budget in (3*big-1,3*big):
        yield make(3,128,(big,)*3,budget),None
    for n in (6,7,8):
        for budget in ((n-1,n,3*n) if n==6 else (3*n,)):
            orders = (tuple(range(n)), (0,2,1,*range(3,n)))
            yield make(n,2,(1,)*(n*(n-1)//2),budget),orders


def packet(g):
    return dict(n=g.nvertices,weights=list(map(list,g.weights)),budget=g.budget,
                weight_bits=g.bit_width,budget_bits=g.budget_bits)


def direct_call(identifier, p, samples):
    if samples is None:
        codes = 'none'
    else:
        encoded = [sum(v*p.nvertices**i for i,v in enumerate(w)) for w in samples]
        codes = '(some ['+','.join(map(str,encoded))+'])'
    narrow = str(identifier=='T01-3sat').lower()
    return f'  {recipes.PROBE}.replay "{identifier}" {narrow} {recipes.lean_instance(p)} {codes}'


def check_direct(entry, p, samples, observed, report):
    built = build_reduction(entry['id'],p)
    formula = built.target
    assert observed['id']==entry['id'] and observed['source']==packet(p)
    assert observed['target']==cnf_data(formula) and count_factor(built)==1
    assert evaluate_formula(formula_spec(entry),entry,p)==predict_parameters(entry,p)==formula.parameters
    originals = set(brute_tours(p)) if samples is None else {w for w in samples if p.accepts(w)}
    found = image(built,originals)
    if samples is None and p.nvertices<=5 and p.bit_width<=2:
        complete = set(models(formula))
        assert complete==set(found.values())
        assert all(built.encode(built.decode(y))==y for y in complete)
        report['complete'] += 1
    assert sorted(observed['witnesses'])==sorted([list(w),list(out),list(w)] for w,out in found.items())
    report['profiles'] += 1
    report['pairs'] += len(found)
    report['positive' if originals else 'negative'] += 1
    report['clauses_compared'] += len(formula.clauses)
    if built.metadata.get('arithmetic'):
        report['active_cost'] += 1
    if p.nvertices>=6:
        report['frontier_layouts'] += 1
    if built.metadata.get('degree_encoding_resolved')=='counter':
        report['counter_layouts'] += 1


def check_route(row, p, observed, report):
    built = build_route(row['id'],p)
    assert observed['id']==row['id'] and observed['source']==packet(p)
    assert observed['factors']==[1]*len(row['steps']) and count_factor(built)==1
    originals = set(brute_tours(p))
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
                                                             'exact_cover_columns/formal','long_walks'))),
        inputs=INPUTS, receipts=('results/tsp-degree-rows-lean.json','results/tsp-arithmetic-lean.json',
                                'results/tsp-cycle-frontier-lean.json','results/raw-coloring-cnf-lean.json'),
        namespace=recipes.NAMESPACE, generated=program, declarations=declarations,
    ) as (run, metadata):
        for identifier in recipes.STEPS:
            fixture = list(direct_cases())
            for offset in range(0,len(fixture),6):
                group = fixture[offset:offset+6]
                calls_to_run = [direct_call(identifier,p,samples) for p,samples in group]
                for seen,(p,samples) in zip(run(prelude,calls_to_run,6),group,strict=True):
                    check_direct(entries[identifier],p,samples,seen,direct)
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
