"""Audit the pre-emission scores and replay the measured signed dispatcher."""

import json
from math import comb
from pathlib import Path

from . import verify_direct_no_cut as signed
from .lean_replay import verify
from .verify_signed_dispatch import audit_sources


def widths_score(slots, bound, groups, narrow):
    uniform = comb(slots, bound + 1) if bound < slots else 0
    widths = list(map(len, groups))
    variables = slots
    clauses = len(widths) + uniform
    literals = sum(widths) + uniform * (bound + 1)
    width = max((*widths, bound + 1 if uniform else 0))
    if narrow:
        split = sum(max(0, w - 3) for w in widths) + uniform * max(0, bound - 2)
        variables += split
        clauses += 3 * split
        literals += 6 * split
        width = min(width, 3)
    return [literals, variables, clauses, width]


def bare_profiles(lean, path):
    sizes = (
        (0, 0, ()),
        (0, 0, ((),)),
        (1, 0, ((0,),)),
        (3, 1, ((), (0,), (0, 2), (0, 1, 2))),
        (9, 3, (tuple(range(9)), (0, 4), tuple(range(5)))),
        (11, 10, (tuple(range(4)),)),
        (13, 1 << 128, ((0, 5), (1, 2, 12))),
        (100, 50, (tuple(range(11)), (1, 12, 14))),
    )
    calls = []
    expected = []
    for slots, bound, groups in sizes:
        tape = [list(row) for row in groups]
        for narrow in (False, True):
            calls.append(f'scoreData (DeletionBareCycleScore.bareMeasure (s:={slots}) '
                         f'{tape} {bound} {str(narrow).lower()})')
            expected.append(widths_score(slots, bound, groups, narrow))
    path.write_text('import Lean.Data.Json\nimport DeletionMeasuredSigned\nopen NPFormal\n' + r'''
def scoreData (s : DeletionFallbackSelector.Score) : Lean.Json :=
  Lean.toJson [s.literals,s.variables,s.clauses,s.width]
def main : IO Unit := do
''' + ''.join(f'  IO.println ({call}).compress\n' for call in calls), encoding='utf-8')
    observed = [json.loads(row) for row in lean('--run', path.name, timeout=180).splitlines()]
    assert observed == expected, (observed, expected)
    assert max(row[2] for row in observed) > 2**90
    return dict(bare_scores=len(expected), largest_direct_clause_count=max(row[2] for row in observed))


def replay(lean, work):
    rewritten = 0

    def measured_lean(*args, **kwargs):
        nonlocal rewritten
        if args[:1] == ('--run',):
            path = work / args[1]
            source = path.read_text(encoding='utf-8')
            old = 'let output := DeletionDirectNoCut.compile'
            assert source.count(old) == 1, path.name
            measured = source.replace('import DeletionDirectNoCut', 'import DeletionMeasuredSigned', 1)
            measured = measured.replace(old, 'let output := DeletionMeasuredSigned.compile', 1)
            path.write_text(measured, encoding='utf-8')
            rewritten += 1
        return lean(*args, **kwargs)

    output = signed.replay(measured_lean, work)
    assert rewritten > 22 and output['cnf_requests'] == output['complete_target_inventories']
    output.update(bare_profiles(lean, work / 'BareMeasures.lean'))
    return output


def main():
    script = Path(__file__).resolve()
    here = script.parent
    verify((), ('DeletionProgramScore', 'DeletionBareCycleScore', 'DeletionMeasuredChoice',
                'DeletionMeasuredFallback', 'DeletionMeasuredSigned'),
           [*audit_sources(), script, here / 'verify_direct_no_cut.py', here / 'verify_mask_cover_dispatch.py',
            here / 'verify_ordered_fan_dispatch.py', here / 'verify_fan_scan.py', here / 'verify_cycle_search.py'],
           replay, 'graph-deletion-measured-fallback-lean.json')


if __name__ == '__main__':
    main()
