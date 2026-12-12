"""Verify the sorted TSP mask, exact weighted sum, and unsigned word bound."""

from collections import Counter
from itertools import combinations, permutations
import json
from pathlib import Path

from np.lab import models
from np.optimality.memory import limit_memory, peak_memory
from np.research.lean_checked_replay import checked_build
from np.tsp import TSP, tsp_to_cnf


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RECEIPT = 'results/tsp-sorted-tour-lean.json'
DECLARATIONS = tuple('NPFormal.SortedTourMask.'+name for name in (
    'key_symm','edges_nodup','neighbors','selected_perm','selected_count','weighted_sum',
    'selected_injective','tour_bound','full_cost','word_width','chosen_width',
)) + tuple('NPFormal.DegreeTwoWeights.'+name for name in ('arc_sum','edge_count','cost_bound','word_fits'))
INPUTS = ('research/tsp/verify_sorted_tour.py','tsp.py','tsp_sizes.py','graphs.py','circuits.py',
          'encodings/full_adder.py','encodings/cell_inputs.py','lab.py','solvers.py')


def cases():
    for n in range(3,7):
        size = n*(n-1)//2
        for b in (1,2,5):
            full = (1 << (b*size))-1
            mixed = sum(((j*j+j//2+1) % (1<<b)) << (b*j) for j in range(size))
            yield n,b,full,n*((1<<b)-1)
            yield n,b,mixed,0
            yield n,b,mixed,n*((1<<b)-1)//2


def inventory(n, b, seed, budget):
    pairs = tuple(combinations(range(n),2))
    values = [[0]*n for _ in range(n)]
    for i,(a,c) in enumerate(pairs):
        values[a][c] = values[c][a] = (seed >> (b*i)) % (1<<b)
    instance = TSP(values,budget,b,max(1,budget.bit_length()))
    rows = []
    for tail in permutations(range(1,n)):
        if tail[0]>=tail[-1]:
            continue
        word = (0,*tail)
        used = {tuple(sorted((word[i],word[(i+1)%n]))) for i in range(n)}
        ordered = [list(edge) for edge in pairs if edge in used]
        cost = sum(values[a][c] for a,c in used)
        mask = [edge in used for edge in pairs]
        assert len(ordered)==n
        rows.append(dict(tour=list(word),edges=ordered,word=mask,cost=cost,accepted=cost<=budget))
    return instance, rows


def check(observed, n, b, seed, budget, stats):
    p, rows = inventory(n,b,seed,budget)
    items = sorted(observed['rows'],key=lambda x:x['tour'])
    mass = n*((1<<b)-1)
    assert observed==dict(n=n,bits=b,seed=seed,budget=budget,mass=mass,width=mass.bit_length(),
                          rows=observed['rows'])
    assert items==sorted(rows,key=lambda x:x['tour'])
    assert len({tuple(row['word']) for row in rows})==len(rows)
    stats['profiles'] += 1
    stats['tours'] += len(rows)
    stats['smaller_word_width'] += int(mass.bit_length()<b+(n-1).bit_length())
    stats['attained_maximum'] += int(any(row['cost']==mass for row in rows))
    for narrow in (False,True):
        reduction = tsp_to_cnf(p,width_three=narrow)
        images = set()
        for row in rows:
            tour = tuple(row['tour'])
            assert p.accepts(tour)==row['accepted']
            if not row['accepted']:
                continue
            bits = reduction.encode(tour)
            assert tuple(bits[:len(row['word'])])==tuple(row['word'])
            assert reduction.target.accepts(bits) and reduction.decode(bits)==tour
            images.add(bits)
            stats['target_inverse_profiles'] += 1
        if n<=4:
            assert set(models(reduction.target))==images
            stats['complete_target_profiles'] += 1


def degree_cases():
    for n in range(5):
        size = n*(n-1)//2
        top = (1 << (2*size))-1
        for mask in range(1<<size):
            yield n,2,top,mask
    layouts = [
        {(0,1),(0,2),(1,2),(3,4),(3,5),(4,5)},
        {(0,1),(1,2),(2,3),(3,4),(4,5),(0,5)},
    ]
    for used in layouts:
        yield 6,1,(1<<15)-1,sum(1<<i for i,e in enumerate(combinations(range(6),2)) if e in used)


def check_degrees(observed, fixture, stats):
    n,b,seed,mask = fixture
    degrees = [0]*n
    edges = cost = 0
    for i,(u,v) in enumerate(combinations(range(n),2)):
        if mask & (1<<i):
            degrees[u] += 1
            degrees[v] += 1
            edges += 1
            cost += (seed >> (b*i)) % (1<<b)
    assert observed==dict(n=n,bits=b,seed=seed,mask=mask,degree=degrees,edge_count=edges,cost=cost)
    stats['degree_profiles'] += 1
    if all(d==2 for d in degrees):
        assert edges==n and cost<=n*((1<<b)-1)
        stats['degree_two'] += 1


def main():
    memory = limit_memory(1450)
    namespace = 'AuditedSortedTours'
    program = f'import SortedTourProbes\nnamespace {namespace}\nend {namespace}\n'
    prelude = f'import {namespace}\nopen NPFormal\n'
    fixtures = list(cases())
    calls = [f'  SortedTourProbes.replay {n} {b} {seed} {k} (by decide) (by decide)'
             for n,b,seed,k in fixtures]
    stats = Counter()
    with checked_build(ROOT,modules=('SortedTourProbes',),local_roots=(HERE,),inputs=INPUTS,receipts=(),
                       namespace=namespace,generated=program,declarations=DECLARATIONS) as (run, metadata):
        for observed,fixture in zip(run(prelude,calls,6),fixtures,strict=True):
            check(observed,*fixture,stats)
        degree_samples = list(degree_cases())
        calls = [f'  SortedTourProbes.degree {n} {b} {seed} {mask} (by decide)'
                 for n,b,seed,mask in degree_samples]
        for observed,fixture in zip(run(prelude,calls,12),degree_samples,strict=True):
            check_degrees(observed,fixture,stats)
    result = dict(successful=True,replay=dict(stats),memory=memory,peak_job_commit_bytes=peak_memory(),**metadata)
    (ROOT/RECEIPT).write_text(json.dumps(result,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(result['replay'],flush=True)


if __name__=='__main__':
    main()
