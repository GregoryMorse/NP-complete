"""Audit signed exact-one terminal witnesses and the retained-port lower bound."""

import json
from itertools import product
from pathlib import Path

from np.families.boolean import TripleFormula
from np.optimality.memory import limit_memory, peak_memory
from np.optimality.relations import make_spec
from np.optimality.spec import fibers
from np.research.lean_checked_replay import checked_build


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
THEOREMS = tuple('NPFormal.ExactOneTerminals.' + name for name in (
    'row_has_at_most_one_input', 'decision_lower_bound', 'binary_terminal',
    'unit_terminal', 'exact_witness', 'decision_count', 'decision4_sound', 'decision4_complete',
)) + tuple('NPFormal.ExactOneBinaryMinimum.' + name for name in (
    'row_rejects_positive', 'no_private_helpers', 'at_least_one_triple',
))
DECISION = ((1, 4, 5), (-2, 4, 6), (-3, 5, 7))
EXACT = (*DECISION, (4, 7, 8))
DECISION4 = ((1, 5, 6), (-2, 5, 7), (-6, 8, 9), (-3, 8, 10), (-4, 9, 11))


def main():
    memory = limit_memory(1450)
    with checked_build(
        ROOT, modules=('ExactOneBinaryMinimum',), local_roots=(HERE,),
        inputs=('research/exact_one_reverse/verify_terminals.py', 'families/boolean.py',
                'optimality/spec.py', 'optimality/relations.py'),
        receipts=(), namespace='ExactOneTerminalAudit',
        generated='import ExactOneBinaryMinimum\n', declarations=THEOREMS,
    ) as (_, metadata):
        decision = fibers(make_spec('or3', family='exact-one', auxiliary=4, contract='decision'), DECISION)
        exact = fibers(make_spec('or3', family='exact-one', auxiliary=5), EXACT)
        # Only the concrete layout is evaluated here. The full candidate
        # catalogue is larger than the generic search incidence budget.
        subject = TripleFormula(11, DECISION4)
        decision4 = tuple(sum(subject.accepts(source + helpers) for helpers in product((False, True), repeat=7))
                          for source in product((False, True), repeat=4))
        assert decision == (0, 1, 1, 1, 1, 1, 2, 1)
        assert exact == (0,) + (1,) * 7
        assert decision4 == tuple(1 if x else y + z + w for x, y, z, w in product((False, True), repeat=4))
        report = dict(successful=True, memory=memory, peak_job_commit_bytes=peak_memory(),
                      decision_tape=DECISION, decision_fibers=decision, exact_tape=EXACT, exact_fibers=exact,
                      or4_decision_tape=DECISION4, or4_decision_fibers=decision4,
                      verified_scope='Retained-input row lower bound and isolated terminal witnesses.',
                      **metadata)
    (ROOT / 'results/exact-one-terminals-lean.json').write_text(
        json.dumps(report, indent=2, sort_keys=True) + '\n', encoding='utf-8',
    )
    print(f'Audited {len(THEOREMS)} signed exact-one terminal declarations.', flush=True)


if __name__ == '__main__':
    main()
