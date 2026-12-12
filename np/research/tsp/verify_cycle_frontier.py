"""Verify the sharp synchronous round bound on degree-two masks."""

from itertools import combinations
import json

from np.optimality.memory import limit_memory, peak_memory
from np.research.lean_checked_replay import checked_build
from np.research.tsp.verify_tour_decoder import HERE, LOCAL, RECEIPT as DECODER, ROOT


RECEIPT = 'results/tsp-cycle-frontier-lean.json'
DECLARATIONS = tuple('NPFormal.CycleFrontier.'+name for name in ('distance', 'rounds_cycle', 'sharp'))
INPUTS = ('research/tsp/verify_cycle_frontier.py', 'tsp.py', 'tsp_sizes.py')


def fixtures():
    for n in range(3, 10):
        order = tuple(range(0,n,2))+tuple(reversed(range(1,n,2)))
        layouts = [(order,)]
        if n>=6:
            layouts.append((order[:3], order[3:]))
        for layout in layouts:
            chosen = {tuple(sorted((u, tour[(i+1) % len(tour)])))
                      for tour in layout for i, u in enumerate(tour)}
            mask = sum(1 << i for i, pair in enumerate(combinations(range(n), 2)) if pair in chosen)
            for depth in sorted({0, n//2-1, n//2, n//2+1}):
                position = layout[0]
                word = [False]*n
                for i, u in enumerate(position):
                    word[u] = min(i, len(position)-i)<=depth
                assert all(word)==(len(layout)==1 and depth>=n//2)
                yield dict(n=n, mask=mask, depth=depth, reachable=word)


def main():
    memory = limit_memory(1450)
    namespace = 'AuditedCycleFrontier'
    program = f'import CycleFrontierProbes\nnamespace {namespace}\nend {namespace}\n'
    prelude = f'import {namespace}\nopen NPFormal\n'
    profiles = list(fixtures())
    with checked_build(ROOT, modules=('CycleFrontierProbes',),
                       local_roots=(HERE, *(ROOT/'research'/name for name in LOCAL)),
                       inputs=INPUTS, receipts=(DECODER,), namespace=namespace,
                       generated=program, declarations=DECLARATIONS) as (run, metadata):
        calls = [f"  CycleFrontierProbes.replay {p['n']} {p['mask']} {p['depth']} (by decide)" for p in profiles]
        assert run(prelude, calls, 8)==profiles
    result = dict(successful=True, replay=dict(profiles=len(profiles), fully_reached=sum(
        all(p['reachable']) for p in profiles)), memory=memory, peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT/RECEIPT).write_text(json.dumps(result, indent=2, sort_keys=True)+'\n', encoding='utf-8')
    print(result['replay'], flush=True)


if __name__=='__main__':
    main()
