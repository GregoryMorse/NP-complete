"""Rebuild both MaxSAT CNF compilers and replay their registered exact routes."""

from collections import Counter
from itertools import product
import json
from pathlib import Path

from np.families.maxsat import MaxSAT, WeightedMaxSAT
from np.formal.check_numeric_routes import data as cnf_data
from np.formulas import evaluate_formula, formula_spec, predict_parameters
from np.lab import models, oracle_models
from np.model import CNF
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor
from np.registry import build_reduction, registry
from np.research.clique_partitions.verify_partition_cnf import image
from np.research.hamiltonian_ports.verify_registered_sat_suffixes import LOCAL
from np.research.lean_checked_replay import checked_build
from np.routing import build_route, route_registry

from . import outgoing_routes as recipes
from .verify import packet


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RECEIPT = 'results/maxsat-cnf-outgoing-lean.json'
BRIDGES = tuple('NPFormal.'+term for term in (
    'PenaltyTape.emit_loss','PenaltyTape.run_semantics','PenaltyTape.run_counts','PenaltyTape.run_shape',
    'PenaltyBound.semantics','PenaltyBound.sizes','PenaltyBound.bounded',
    'MaxSatPenaltyRows.score_le_live','MaxSatPenaltyRows.split_score',
    'MaxSatPenaltyRows.weighted_guard','MaxSatPenaltyRows.weighted_loss',
    'MaxSatCNF.unweightedBuild','MaxSatCNF.weightedBuild','MaxSatCNF.maxSat',
    'MaxSatCNF.maxThree','MaxSatCNF.weightedSat','MaxSatCNF.weightedThree',
))
MINIMA = tuple('NPFormal.MaxSatCNFBounds.'+term for term in (
    'missing_clauses','exact_cube','exact_variables','tagged_variables','twoCode','sufficient_precision',
))
INPUTS = (
    'research/maxsat/outgoing_routes.py','research/maxsat/verify_outgoing.py',
    'research/circuits/registered_sat_circuit.py','research/color_tables/raw_coloring_routes.py',
    'research/clique_partitions/partition_cnf_routes.py',
    'encodings/functional.py','encodings/full_adder.py','families/maxsat.py','circuits.py','formulas.py',
    'formal/generate_numeric_routes.py','registry.py','routing.py','reductions.py','routes.json','reductions.json',
)


def direct_cases(source):
    rows = ((),(1,),(-1,),(1,-1))
    if source=='maxsat':
        tapes = [CNF(0,()),CNF(0,((),))]
        tapes += [CNF(1,tuple(row for i,row in enumerate(rows) if mask & (1<<i))) for mask in range(16)]
        tapes += [
            CNF(4,((1,-2,3,4),(1,),(1,),())),
            CNF(3,((1,-1,1,2,-3),(-1,),(-1,))),
            CNF(2,((1,),(1,),(1,),(1,),(-1,),(-1,),(-1,),())),
        ]
        return [
            MaxSAT(tape,threshold) for tape in tapes
            for threshold in dict.fromkeys((-2**76,-1,0,1,len(tape.clauses)-1,len(tape.clauses),len(tape.clauses)+1,2**76))
        ]
    weighted = recipes.weighted
    layouts = [
        weighted(1,(row,),(a,),(h,),b) for row,h,a in product(rows,(False,True),(0,1,3))
        for b in sorted({0,max(0,a-1),a,a+1})
    ]
    layouts += [
        weighted(4,((1,-2,3,4),(),(-1,),(3,-3),(2,2,2,4,4)),(7,3,2,14,9),
                 (True,False,False,False,False),b) for b in (0,2,3,4,5,14,28,2**95)
    ]
    layouts += [
        weighted(0,()), weighted(0,((),),(0,),(True,)),
        weighted(1,((1,),(-1,),()),(0,2**94,1),(False,False,False),2**94,bits=(128,128)),
        weighted(3,((1,-2,3,-1),(1,),(-1,),()),(4,0,3,5),(True,True,True,False),9),
    ]
    return list(dict.fromkeys(layouts))


def code(bits):
    return sum(int(bit)<<i for i,bit in enumerate(bits))


def branch(p):
    if isinstance(p,MaxSAT):
        if p.threshold<=0:
            return 'free'
        return 'threshold' if p.threshold>sum(map(bool,p.cnf.clauses)) else 'active'
    if any(h and not c for h,c in zip(p.hard,p.cnf.clauses,strict=True)):
        return 'hard_empty'
    fixed = sum(a for a,h,c in zip(p.weights,p.hard,p.cnf.clauses,strict=True) if not h and not c)
    if fixed>p.budget:
        return 'over_budget'
    mass = sum(a for a,h,c in zip(p.weights,p.hard,p.cnf.clauses,strict=True) if not h and c)
    return 'active' if p.budget-fixed<mass else 'inactive'


def check_direct(entry, p, observed, report):
    built = build_reduction(entry['id'],p)
    formula = built.target
    assert observed['id']==entry['id'] and observed['source']==packet(p)
    assert observed['target']==cnf_data(formula) and count_factor(built)==1
    assert evaluate_formula(formula_spec(entry),entry,p)==predict_parameters(entry,p)==formula.parameters
    originals = set(oracle_models(p))
    found = image(built,originals)
    complete = set(models(formula))
    assert complete==set(found.values())
    assert all(built.encode(built.decode(y))==y for y in complete)
    assert sorted(observed['witnesses'])==sorted([code(w),list(out),code(w)] for w,out in found.items())
    report['profiles'] += 1
    report['pairs'] += len(found)
    report['positive' if originals else 'negative'] += 1
    report[branch(p)] += 1


def check_route(row, p, observed, report):
    built = build_route(row['id'],p)
    assert observed['id']==row['id'] and observed['source']==packet(p)
    assert observed['factors']==[1]*len(row['steps']) and count_factor(built)==1
    originals = set(oracle_models(p))
    assert sorted(observed['inverse'])==sorted([code(w),code(w)] for w in originals)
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


def check_tagged(n, observed):
    p = MaxSAT(CNF(n,()),-3)
    exact = build_reduction('K25-verifier-maxsat-sat',p)
    source = set(oracle_models(p))
    found = image(exact,source)
    assert exact.target==CNF(n,()) and set(models(exact.target))==set(found.values())
    target = CNF(n+1,())
    assert observed['source']==packet(p) and observed['target']==cnf_data(target)
    expected = [[code(w),tag,[*y,bool(tag)],code(w),tag] for w,y in found.items() for tag in (0,1)]
    assert sorted(observed['witnesses'])==sorted(expected)
    complete = set(models(target))
    assert complete=={tuple(y) for _,_,y,_,_ in expected}
    assert len(complete)==2*len(source)>len(source)
    return len(complete)


def main():
    memory = limit_memory(1450)
    data,catalogue = registry(),route_registry()
    routes = recipes.selected(data,catalogue)
    program,(prelude,calls),names,ids = recipes.generate(data,catalogue)
    entries = {row['id']:row for row in data['implementations']}
    declarations = [*BRIDGES,*MINIMA,*(f'NPFormal.{recipes.NAMESPACE}.{name}{tail}' for name in names
                              for tail in ('','_factor','_witnesses'))]
    direct, composed = Counter(), Counter()
    with checked_build(
        ROOT, modules=recipes.IMPORTS,
        local_roots=(HERE,*(ROOT/'research'/p for p in (*LOCAL,'hamiltonian_ports','clique_partitions',
                                                      'exact_cover_columns/formal'))),
        inputs=INPUTS, receipts=('results/maxsat-routes-lean.json','results/raw-coloring-cnf-lean.json'),
        namespace=recipes.NAMESPACE, generated=program, declarations=declarations,
    ) as (run, metadata):
        for identifier,(source,target,*_) in recipes.STEPS.items():
            fixture = direct_cases(source)
            for offset in range(0,len(fixture),20):
                group = fixture[offset:offset+20]
                values = ','.join(recipes.lean_instance(p) for p in group)
                narrow = str(target=='3sat').lower()
                fn = recipes.VIEWS[source]+'Direct'
                call = f'  {recipes.PROBE}.{fn} "{identifier}" {narrow} [{values}]'
                for seen,p in zip(run(prelude,[call],1),group,strict=True):
                    check_direct(entries[identifier],p,seen,direct)
        widths = range(7)
        tagged = sum(check_tagged(n,seen) for n,seen in zip(
            widths,run(prelude,[f'  {recipes.PROBE}.tagged {k}' for k in widths],7),strict=True))
        for offset in range(0,len(calls),6):
            cases = ((r,p) for r in routes[offset:offset+6] for p in recipes.fixtures(
                r['source'],large_layout=recipes.base.large_layout(r)))
            for seen,(row,p) in zip(run(prelude,calls[offset:offset+6],6),cases,strict=True):
                check_route(row,p,seen,composed)
    result = dict(successful=True,routes=ids,route_steps={r['id']:r['steps'] for r in routes},
                  direct_variants=list(recipes.STEPS),memory=memory,peak_job_commit_bytes=peak_memory(),
                  replay=dict(direct=dict(direct),routes=dict(composed),
                              tagged=dict(profiles=len(widths),pairs=tagged)),**metadata)
    (ROOT/RECEIPT).write_text(json.dumps(result,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(result['replay'],flush=True)


if __name__=='__main__':
    main()
