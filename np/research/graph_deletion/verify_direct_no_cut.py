"""Check direct graph verdicts and the full signed compiler selection."""

from collections import Counter
from itertools import combinations, permutations
import json
from pathlib import Path

from np.families.deletions import GraphDeletion
from np.graphs import Graph

from .lean_replay import verify
from .verify_cycle_search import LEAN_KINDS
from .verify_mask_cover_dispatch import FIXTURE as MASK_COVER_FIXTURE
from .verify_mask_cover_dispatch import cases as prior_cases
from .verify_mask_cover_dispatch import expected_answer, request
from .verify_signed_dispatch import audit_sources, edge_tape


FIXTURE = MASK_COVER_FIXTURE.replace('import DeletionDiscoveredMaskCover', 'import DeletionDirectNoCut').replace(
    'let output := DeletionDiscoveredMaskCover.compile', 'let output := DeletionDirectNoCut.compile',
) + r'''
def directNoCutData {n : Nat} (kind : Kind) (entries : Edges n) : Lean.Json :=
  Lean.toJson ((List.range (2^entries.length)).map (fun mask =>
    let raw := entries.zipIdx.filterMap (fun (e,i) => if mask.testBit i then some e else none)
    DeletionDirectNoCut.check kind raw))
'''


def probe(lean, path, calls):
    path.write_text(FIXTURE + '\ndef main : IO Unit := do\n' +
                    ''.join(f'  IO.println ({call}).compress\n' for call in calls), encoding='utf-8')
    return [json.loads(row) for row in lean('--run', path.name, timeout=180).splitlines()]


def census(lean, path):
    counts = {}
    for kind, lean_kind in LEAN_KINDS.items():
        directed = lean_kind in ('directedVertex', 'directedArc')
        largest_order = 4 if directed else 5
        checked = 0
        for order in range(largest_order + 1):
            pairs = permutations if directed else combinations
            universe = tuple(pairs(range(order), 2))
            query = f'directNoCutData (n:={order}) .{lean_kind} {edge_tape(universe)}'
            observed, = probe(lean, path, [query])
            expected = []
            for mask in range(1 << len(universe)):
                tape = tuple(edge for slot, edge in enumerate(universe) if mask >> slot & 1)
                source = GraphDeletion(Graph(order, tape, directed=directed), 0, kind)
                expected.append(source.accepts((False,) * source.slots))
            assert observed == expected, (kind, order)
            checked += len(expected)
        counts[kind] = checked
    assert sum(counts.values()) == 10_532, counts
    return counts


def cases():
    yield from prior_cases()
    for narrow in (False, True):
        path = tuple((i, i+1) for i in range(15))
        cycle = tuple((i, (i+1) % 11) for i in range(11))
        dag = tuple((i, i+1) for i in range(15)) + tuple((i, i+2) for i in range(14))
        for name, kind, graph, budget, strategy in (
            ('odd-path-zero', 'odd-cycle-transversal', Graph(16, path, directed=False), 0, 'auto'),
            ('odd-path-budget', 'odd-cycle-transversal', Graph(16, path, directed=False), 1, 'auto'),
            ('odd-cycle-11', 'odd-cycle-transversal', Graph(11, cycle, directed=False), 1, 'cycles'),
            ('directed-dag-budget', 'directed-feedback-vertex-set', Graph(16, dag, directed=True), 1, 'auto'),
        ):
            yield name, GraphDeletion(graph, budget, kind), 'auto', strategy, narrow


def replay(lean, work):
    path = work / 'DirectNoCutCompiler.lean'
    verdicts = census(lean, path)
    values = tuple(cases())
    comparisons = Counter()
    stress = []
    for first in range(0, len(values), 4):
        batch = values[first:first+4]
        expected = [expected_answer(*case[1:]) for case in batch]
        calls = [request(*case[1:], want, projected) for case, (want, projected) in zip(batch, expected, strict=True)]
        if any(case[1].slots >= 8 for case in batch):
            observed = [probe(lean, path, [call])[0] for call in calls]
        else:
            observed = probe(lean, path, calls)
        records = zip(batch, observed, expected, strict=True)
        for index, (case, got, (want, projected)) in enumerate(records, first):
            name, source, budget, graph, narrow = case
            assert got == want, (name, source.kind, budget, graph, narrow)
            output = got['compiler']
            comparisons[output['branch']] += 1
            if index >= len(values) - 8:
                assert got['cover_verdict'] is None, name
                stress.append(dict(name=name, order=source.graph.nvertices, width=3 if narrow else 'CNF',
                                   branch=output['branch'], models=len(output['words']), projected=projected))
    assert len(stress) == 8
    assert set(comparisons) == {'below_floor', 'budget_only', 'cycles', 'empty', 'negative', 'reachability',
                                'slack_cover', 'tight_clauses', 'tight_table', 'zero'}
    return dict(direct_verdicts=verdicts, cnf_requests=len(values), complete_target_inventories=len(values),
                branches=dict(sorted(comparisons.items())), uncovered_stress=stress)


def main():
    script = Path(__file__).resolve()
    here = script.parent
    verify((), ('DeletionNoCutBits', 'DeletionNoCutForest', 'DeletionNoCutReach', 'DeletionDirectNoCut'),
           [*audit_sources(), script, here / 'verify_mask_cover_dispatch.py', here / 'verify_ordered_fan_dispatch.py',
            here / 'verify_fan_scan.py', here / 'verify_cycle_search.py'],
           replay, 'graph-deletion-direct-no-cut-lean.json')


if __name__ == '__main__':
    main()
