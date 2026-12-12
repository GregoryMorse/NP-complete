"""Audit projection width for exact-one and NAE with unrestricted auxiliaries."""

import json
from pathlib import Path

from np.optimality.memory import limit_memory, peak_memory
from np.research.lean_checked_replay import checked_build


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
THEOREMS = ('NPFormal.TripleWidth.projected_width_minimum', 'NPFormal.TripleWidth.counted_width_minimum')


def main():
    memory = limit_memory(1450)
    with checked_build(
        ROOT, modules=('TripleWidth',), local_roots=(HERE,),
        inputs=('research/triples/verify_width.py',), receipts=(),
        namespace='TripleWidthAudit', generated='import TripleWidth\n', declarations=THEOREMS,
    ) as (_, metadata):
        report = dict(successful=True, memory=memory, peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT / 'results/triple-width-lean.json').write_text(
        json.dumps(report, indent=2, sort_keys=True) + '\n', encoding='utf-8',
    )
    print(f'Audited {len(THEOREMS)} projection-width theorems.', flush=True)


if __name__ == '__main__':
    main()
