"""Audit the positive exact-one complement-wire specification."""

import json
from pathlib import Path

from np.optimality.memory import limit_memory, peak_memory
from np.research.lean_checked_replay import checked_build


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
THEOREMS = tuple('NPFormal.ExactOnePositiveWires.' + name for name in (
    'literal_values', 'tape_semantics', 'encode_forces', 'recover_word', 'witnessed',
    'emitted_size', 'tape_positive', 'no_wires_is_positive', 'tape_width',
))


def main():
    memory = limit_memory(1450)
    with checked_build(
        ROOT, modules=('ExactOnePositiveWires',), local_roots=(HERE,),
        inputs=('research/exact_one_reverse/verify_positive_wires.py',), receipts=(),
        namespace='ExactOnePositiveWireAudit',
        generated='import ExactOnePositiveWires\n', declarations=THEOREMS,
    ) as (_, metadata):
        report = dict(successful=True, memory=memory, peak_job_commit_bytes=peak_memory(),
                      scope='Complement-wire tape with an abstract complete slot allocation.',
                      registered_allocator_refined=False, **metadata)
    (ROOT / 'results/exact-one-positive-wires-lean.json').write_text(
        json.dumps(report, indent=2, sort_keys=True) + '\n', encoding='utf-8',
    )
    print(f'Audited {len(THEOREMS)} positive exact-one wire declarations.', flush=True)


if __name__ == '__main__':
    main()
