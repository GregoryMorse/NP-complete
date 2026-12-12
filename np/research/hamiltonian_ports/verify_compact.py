"""Check the exact final-guard contraction on raw and registered layouts."""

from itertools import product
import json

from np.graphs import cycles
from np.hamiltonian import _port_graph, directed_to_undirected
from np.optimality.memory import limit_memory, peak_memory
from np.registry import build_reduction
from np.research.lean_checked_replay import checked_build

from .compact import contract
from .verify import HERE, PRIMITIVES, ROOT, logical_graph, production_cases, raw_cases


def check(source, layout, undirected):
    built=contract(source,layout)
    before=list(cycles(source))
    after=list(cycles(built.target))
    assert len(set(before)) == len(before) == len(after) == len(set(after))
    assert {built.encode(w) for w in before} == set(after)
    assert {built.decode(w) for w in after} == set(before)
    assert all(built.decode(built.encode(w)) == w for w in before)
    assert all(built.encode(built.decode(w)) == w for w in after)
    removed=built.metadata['removed_guards']
    if undirected:
        split=directed_to_undirected(built.target)
        split_before=directed_to_undirected(source)
        split_size=split.target.size
        assert split_before.target.size.vertices-split_size.vertices == 3*removed
        assert split_before.target.size.edges-split_size.edges == 4*removed
        assert {split.encode(w) for w in after} == set(cycles(split.target))
    return removed,len(before)


def records():
    for (rows,clauses),(mandatory,undirected) in product(raw_cases(),product((False,True),repeat=2)):
        graph,layout=_port_graph(rows,clauses,mandatory=mandatory)
        yield 'raw',check(graph,layout,undirected)
    for key in PRIMITIVES:
        for source in production_cases():
            if key.endswith('3sat') and not source.is_3cnf:
                continue
            built=build_reduction(key,source)
            layout=built.metadata or {}
            if 'rows' in layout:
                yield 'registered',check(logical_graph(built.target,layout),layout,not built.target.directed)


def main():
    memory=limit_memory(1450)
    module='PortEndContraction'
    proofs=[f'NPFormal.{module}.{name}' for name in
            ('original_segment','compact_segment','directed_savings','split_savings')]
    with checked_build(
        ROOT,modules=(module,),local_roots=(HERE,),
        inputs=('research/hamiltonian_ports/compact.py','research/hamiltonian_ports/verify_compact.py'),
        receipts=('results/hamiltonian-guarded-ports-lean.json',),
        namespace='PortEndContractionAudit',generated=f'import {module}\n',declarations=proofs,
    ) as (_,metadata):
        stats={}
        for kind,(removed,cycles_count) in records():
            group=stats.setdefault(kind,dict(profiles=0,strict_size_improvements=0,guards_removed=0,tours=0))
            group['profiles']+=1
            group['strict_size_improvements']+=removed>0
            group['guards_removed']+=removed
            group['tours']+=cycles_count
        assert all(g['tours']>0 and g['strict_size_improvements']>0 for g in stats.values())
    report=dict(successful=True,replay=stats,memory=memory,peak_job_commit_bytes=peak_memory(),**metadata)
    (ROOT/'results/hamiltonian-final-guard-contraction-lean.json').write_text(
        json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(stats,flush=True)


if __name__ == '__main__':
    main()
