"""Verify that the retained Steiner frontier needs n-1 rounds in the worst case."""

import json
from pathlib import Path

from np.optimality.memory import limit_memory, peak_memory
from np.research.lean_checked_replay import checked_build
from np.research.tsp.verify_tour_decoder import LOCAL


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RECEIPT = 'results/steiner-path-frontier-lean.json'
DECLARATIONS = tuple('NPFormal.PathFrontierBound.'+term for term in ('line_rounds','path_is_valid','path_minimum'))
INPUTS = ('research/steiner/verify_path_frontier.py','families/steiner.py','encodings/functional.py')


def main():
    memory = limit_memory(1450)
    namespace = 'AuditedSteinerPath'
    program = f'import PathFrontierProbes\nnamespace {namespace}\nend {namespace}\n'
    prelude = f'import {namespace}\nopen NPFormal\n'
    cases = [(edges,depth) for edges in range(10) for depth in sorted({0,max(0,edges-1),edges,edges+1})]
    with checked_build(ROOT, modules=('PathFrontierProbes',), inputs=INPUTS, receipts=(),
                       local_roots=(HERE,*(ROOT/'research'/name for name in (*LOCAL,'tsp'))),
                       namespace=namespace, generated=program, declarations=DECLARATIONS) as (run, metadata):
        calls = [f'  PathFrontierProbes.replay {edges} {depth}' for edges,depth in cases]
        for observed,(edges,depth) in zip(run(prelude,calls,8),cases,strict=True):
            assert observed==dict(vertices=edges+1,depth=depth,reached=[v<=depth for v in range(edges+1)])
    result = dict(successful=True,replay=dict(profiles=len(cases),rejecting_depths=sum(
        depth<edges for edges,depth in cases)),memory=memory,peak_job_commit_bytes=peak_memory(),**metadata)
    (ROOT/RECEIPT).write_text(json.dumps(result,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(result['replay'],flush=True)


if __name__=='__main__':
    main()
