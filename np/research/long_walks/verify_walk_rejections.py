"""Replay order, component and forest certificates against the LW02 false output."""

from collections import Counter, deque
from itertools import combinations
import json

from np.families.walks import LongestWalk
from np.graphs import Graph
from np.lab import oracle_models
from np.optimality.memory import limit_memory, peak_memory
from np.registry import build_reduction, registry
from np.research.lean_checked_replay import checked_build
from . import verify_walk_live as live


RECEIPT = 'results/optimality/long-walk-rejection-lean.json'
RENDER = 'WalkRejectionProbes'
NAMESPACE = 'AuditedWalkRejections'
DECLARATIONS = tuple('NPFormal.WalkRejection.'+name for name in (
    'reject','false_minimum','over_order','same_group','too_small','forest_cycle','forest_reject',
))


def inventory(g):
    roots = [-1]*g.nvertices
    parent = [-1]*g.nvertices
    depth = [0]*g.nvertices
    for r in range(g.nvertices):
        if roots[r]>=0:
            continue
        roots[r] = parent[r] = r
        pending = deque([r])
        while pending:
            u = pending.popleft()
            for v in g.adjacency[u]:
                if roots[v]<0:
                    roots[v] = r
                    parent[v] = u
                    depth[v] = depth[u]+1
                    pending.append(v)
    groups = Counter(roots)
    return roots,parent,depth,groups


def certificates():
    for n in range(5):
        ordered = tuple(combinations(range(n),2))
        for mask in range(1<<len(ordered)):
            g = Graph(n,tuple(e for j,e in enumerate(ordered) if mask & (1<<j)),False)
            labels,parent,depth,groups = inventory(g)
            for kind in ('longest-path','longest-cycle'):
                for k in dict.fromkeys((-2,n-1,n,n+1)):
                    p = LongestWalk(g,k,kind)
                    if p.minimum>n:
                        yield p,mask,'order',()
                    elif n!=1 and p.minimum>max(groups.values(),default=0):
                        yield p,mask,'component',(labels,)
                    elif p.cyclic and len(g.edges)==n-len(groups):
                        yield p,mask,'forest',(parent,depth)


def call(p, mask, certificate, args):
    n = p.graph.nvertices
    numeric = f'{n} {mask} {max(p.threshold,0)}'
    cyclic = live.truefalse(p.cyclic)
    if certificate=='order':
        return f'  {RENDER}.order {cyclic} {numeric} (by decide)'
    data = ' '.join(f'({RENDER}.values {v} rfl)' for v in args)
    if certificate=='component':
        return f'  {RENDER}.components {cyclic} {numeric} {data} (by decide) (by decide)'
    return f'  {RENDER}.forest {numeric} {data} (by decide)'


def main():
    memory = limit_memory(1450)
    entries = live.entries(registry())
    cases = list(certificates())
    generated = f'import {RENDER}\nnamespace {NAMESPACE}\nend {NAMESPACE}\n'
    prelude = f'import {NAMESPACE}\nopen NPFormal\n'
    report = Counter()
    with checked_build(
        live.ROOT, modules=(RENDER,),
        local_roots=(live.HERE,*(live.ROOT/'research'/p for p in (*live.LOCAL,'hamiltonian_ports','exact_cover_columns/formal'))),
        inputs=('research/long_walks/verify_walk_rejections.py',), receipts=(live.RECEIPT,),
        namespace=NAMESPACE, generated=generated, declarations=DECLARATIONS,
    ) as (run, metadata):
        for i in range(0,len(cases),16):
            batch = cases[i:i+16]
            for observed,(p,_,why,_) in zip(run(prelude,[call(*row) for row in batch],16),batch,strict=True):
                assert observed==dict(n=p.graph.nvertices,cyclic=p.cyclic,reason=why,target=dict(n=0,clauses=[[]]))
                assert not list(oracle_models(p))
                report[why] += 1
                for entry in entries:
                    if entry['source']==p.kind:
                        f = build_reduction(entry['id'],p).target
                        assert (f.nvars,f.clauses)==(0,((),))
                        report['primitive_profiles'] += 1
    result = dict(successful=True,replay=dict(report),memory=memory,peak_job_commit_bytes=peak_memory(),**metadata)
    (live.ROOT/RECEIPT).write_text(json.dumps(result,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(result['replay'],flush=True)


if __name__=='__main__':
    main()
