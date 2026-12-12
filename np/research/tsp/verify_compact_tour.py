"""Audit the TSP CNF reference with the sharp depth and unsigned width."""

from collections import Counter
import json

from np.model import CNF
from np.optimality.memory import limit_memory, peak_memory
from np.research.hamiltonian_ports.verify_registered_sat_suffixes import LOCAL
from np.research.lean_checked_replay import checked_build
from np.research.tsp.registered_routes import instance, lean_instance
from np.research.tsp.verify_registered_routes import RECEIPT as REGISTERED, packet
from np.research.tsp.verify_tour_decoder import HERE, ROOT
from np.solvers import models
from np.tsp import brute_tours, tsp_to_cnf


RECEIPT = 'results/tsp-compact-cnf-lean.json'
DECLARATIONS = tuple('NPFormal.CompactTourCNF.'+term for term in (
    'width_le_registered','topology_valid','arith_valid','live_valid','live_bounded','sat','three',
))
INPUTS = ('research/tsp/verify_compact_tour.py','tsp.py','tsp_sizes.py')


def fixtures():
    yield instance(0,1,(),0),None
    yield instance(3,1,(0,1,0),0),None
    yield instance(3,1,(1,0,1),2),None
    yield instance(4,2,(0,1,0,3,1,1),3),None
    yield instance(5,1,(0,)*10,0),None
    for n in (6,7,8):
        samples = (tuple(range(n)),(0,2,1,*range(3,n)))
        size = n*(n-1)//2
        yield instance(n,1,(0,)*size,0),samples
        yield instance(n,1,(1,)*size,n),samples


def check(narrow, p, samples, observed, report):
    baseline = tsp_to_cnf(p,width_three=narrow)
    target = CNF(observed['target']['n'],tuple(map(tuple,observed['target']['clauses'])))
    assert observed['source']==packet(p)
    n = p.nvertices
    e = n*(n-1)//2
    removed_round_rows = (n-1)*(n-1-n//2) if n>=6 else 0
    maximum = n*((1 << p.bit_width)-1)
    removed_bits = p.bit_width+(n-1).bit_length()-maximum.bit_length() if n>=3 and p.budget<maximum else 0
    prefix = n-2 if narrow else 0
    saved = (
        (n+prefix)*removed_round_rows+(3*e+1)*removed_bits,
        (4*n-2+3*prefix)*removed_round_rows+(10*e+4)*removed_bits,
        (10*n-6+6*prefix)*removed_round_rows+(30*e+9)*removed_bits,
    )
    assert saved==tuple(baseline.target.parameters[k]-target.parameters[k] for k in ('n','m','L'))
    assert baseline.target.parameters['k']==target.parameters['k']
    finals = set()
    decoded = set()
    for a,w,b in observed['witnesses']:
        assert a==b and p.accepts(tuple(a)) and target.accepts(tuple(w))
        finals.add(tuple(w))
        decoded.add(tuple(a))
    expected = set(brute_tours(p)) if samples is None else {a for a in samples if p.accepts(a)}
    assert decoded==expected and len(finals)==len(expected)
    if samples is None:
        assert set(models(target))==finals
        report['complete'] += 1
    report['profiles'] += 1
    report['strictly_smaller'] += int(any(saved))
    report['variables_saved'] += saved[0]
    report['clauses_saved'] += saved[1]
    report['occurrences_saved'] += saved[2]
    report['witnesses'] += len(expected)


def main():
    memory = limit_memory(1450)
    namespace = 'AuditedCompactTours'
    program = f'import CompactTourProbes\nnamespace {namespace}\nend {namespace}\n'
    prelude = f'import {namespace}\nopen NPFormal\n'
    cases = [(narrow,p,samples) for narrow in (False,True) for p,samples in fixtures()]
    calls = []
    for narrow,p,samples in cases:
        if samples is None:
            codes = 'none'
        else:
            word = [sum(v*p.nvertices**i for i,v in enumerate(w)) for w in samples]
            codes = '(some ['+','.join(map(str,word))+'])'
        calls.append(f'  CompactTourProbes.replay {str(narrow).lower()} {lean_instance(p)} {codes}')
    report = Counter()
    with checked_build(
        ROOT, modules=('CompactTourProbes',), inputs=INPUTS, receipts=(REGISTERED,),
        local_roots=(HERE,*(ROOT/'research'/name for name in (*LOCAL,'hamiltonian_ports','clique_partitions',
                                                             'exact_cover_columns/formal','long_walks'))),
        namespace=namespace, generated=program, declarations=DECLARATIONS,
    ) as (run, metadata):
        for observed,(narrow,p,samples) in zip(run(prelude,calls,2),cases,strict=True):
            check(narrow,p,samples,observed,report)
    result = dict(successful=True,replay=dict(report),memory=memory,peak_job_commit_bytes=peak_memory(),**metadata)
    (ROOT/RECEIPT).write_text(json.dumps(result,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(result['replay'],flush=True)


if __name__=='__main__':
    main()
