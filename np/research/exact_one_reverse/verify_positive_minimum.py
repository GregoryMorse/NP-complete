"""Audit the minimum size of an independent positive complement-wire bank."""

import json
from pathlib import Path

from np.optimality.memory import limit_memory, peak_memory
from np.research.lean_checked_replay import checked_build


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
THEOREMS = tuple('NPFormal.ExactOnePositiveMinimum.' + name for name in (
    'minima', 'guards_size', 'guards_lift', 'guards_collapse',
))


def main():
    memory = limit_memory(1450)
    with checked_build(
        ROOT, modules=('ExactOnePositiveMinimum',), local_roots=(HERE,),
        inputs=('research/exact_one_reverse/verify_positive_minimum.py',), receipts=(),
        namespace='ExactOnePositiveMinimumAudit',
        generated='import ExactOnePositiveMinimum\n', declarations=THEOREMS,
    ) as (_, metadata):
        report = dict(successful=True, memory=memory, peak_job_commit_bytes=peak_memory(),
                      parameter_order=['reference_wires', 'guard_triples'],
                      attained=['2', 'r+1'], **metadata)
    (ROOT / 'results/exact-one-positive-minimum-lean.json').write_text(
        json.dumps(report, indent=2, sort_keys=True) + '\n', encoding='utf-8',
    )
    print(f'Audited {len(THEOREMS)} complement-wire minimum declarations.', flush=True)


if __name__ == '__main__':
    main()
