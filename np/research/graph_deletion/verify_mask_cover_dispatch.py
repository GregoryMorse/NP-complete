"""Replay the no-cut shortcut with exact signed CNF inventories."""

from collections import Counter
from itertools import product
import json
from pathlib import Path

from np.families.deletion_views import cover_view
from np.families.deletions import GraphDeletion
from np.graphs import Graph

from .lean_replay import verify
from .verify_cycle_search import LEAN_KINDS
from .verify_ordered_fan_dispatch import compiler_cases as ordered_cases
from .verify_signed_dispatch import SIGNED_FIXTURE, audit_sources, edge_tape, prepare


FIXTURE = 'import DeletionDiscoveredMaskCover\n' + SIGNED_FIXTURE + r'''
def maskCoverSigned {n : Nat} (kind : Kind) (raw : Edges n) (k : Int)
    (budget : BudgetRequest) (graph : GraphRequest) (narrow : Bool) (probe : Probe)
    (clean : raw.all (fun e => decide (e.1 ≠ e.2)) = true) (simple : raw.Nodup)
    (ordered : kind = .forest → raw.all (fun e => decide (e.1 < e.2)) = true) : Lean.Json :=
  let shape := cleanGraph kind raw clean simple ordered
  let output := DeletionDiscoveredMaskCover.compile kind raw shape k budget graph narrow
  let verdict := if 0 < k ∧ 0 < slots n raw.length kind then
    (DeletionDiscoveredMaskCover.discover raw k.toNat kind shape).map
      (fun cert => cert.view.edges.isEmpty)
    else none
  Lean.Json.mkObj [("compiler",signedData kind raw shape k narrow probe output),
    ("cover_verdict",Lean.toJson verdict)]
'''


def cases():
    yield from ordered_cases()

    # These cases exercise the former memory limit of the parity preflight.
    triangle = ((0, 1), (0, 2), (1, 2))
    for copies, narrow in product((2, 3), (False, True)):
        order = 3 + 3*copies
        spokes = tuple((endpoint, 3 + i*copies + j) for i, edge in enumerate(triangle)
                       for endpoint in edge for j in range(copies))
        graph = Graph(order, triangle + spokes, directed=False)
        yield f'odd-fan-{order}', GraphDeletion(graph, 2, 'odd-cycle-transversal'), 'auto', 'auto', narrow

    vertex = 'directed-feedback-vertex-set'
    arc = 'directed-feedback-arc-set'
    reciprocal = ((0, 1), (1, 0))
    doubled_triangle = triangle + tuple((b, a) for a, b in triangle)
    ports = ((0, 1), (2, 3), (1, 2), (1, 4), (4, 2), (3, 0), (3, 5), (5, 0))
    cycle = ((0, 1), (1, 2), (2, 0))
    for label, order, tape, k, kind, strategy in (
        ('reciprocal-empty-base', 3, (), 1, vertex, 'auto'),
        ('reciprocal-tight', 2, reciprocal, 1, vertex, 'auto'),
        ('reciprocal-below', 3, doubled_triangle, 1, vertex, 'auto'),
        ('reciprocal-slack', 4, reciprocal, 2, vertex, 'auto'),
        ('reciprocal-rejected', 3, cycle, 1, vertex, 'reachability'),
        ('ports-tight', 6, ports, 1, arc, 'auto'),
        ('ports-rejected', 6, ports, 2, arc, 'cycles'),
        ('ports-empty', 2, (), 1, arc, 'auto'),
    ):
        for narrow in (False, True):
            source = GraphDeletion(Graph(order, tape, directed=True), k, kind)
            yield label, source, 'auto', strategy, narrow


def probe(lean, path, calls):
    path.write_text(FIXTURE + '\ndef main : IO Unit := do\n' +
                    ''.join(f'  IO.println ({call}).compress\n' for call in calls), encoding='utf-8')
    return [json.loads(row) for row in lean('--run', path.name, timeout=180).splitlines()]


def expected_answer(source, budget, graph, narrow):
    _, compiler, projected = prepare(source, budget, graph, narrow)
    view = cover_view(source) if source.threshold > 0 and source.slots else None
    verdict = None
    if view is not None:
        verdict = not view.edges
        assert verdict == source.accepts((False,)*source.slots)
    return dict(compiler=compiler, cover_verdict=verdict), projected


def request(source, budget, graph, narrow, expected, projected):
    words = expected['compiler']['words']
    sample = (f'(.images {[(u, v) for u, v, _ in words]})' if projected else
              f'(.masks {list(range(1 << source.slots))})')
    return (f'maskCoverSigned (n:={source.graph.nvertices}) .{LEAN_KINDS[source.kind]} '
            f'{edge_tape(source.graph.edges)} ({source.threshold}) .{budget} .{graph} '
            f'{str(narrow).lower()} {sample} (by decide) (by decide) (by decide)')


def replay(lean, work):
    values = tuple(cases())
    counts = Counter()
    branches = set()
    stress = []
    path = work / 'MaskCoverCompiler.lean'
    for start in range(0, len(values), 4):
        batch = values[start:start+4]
        expected = [expected_answer(*case[1:]) for case in batch]
        calls = [request(*case[1:], want, projected) for case, (want, projected) in zip(batch, expected, strict=True)]
        if any(case[1].slots >= 8 for case in batch):
            observed = [probe(lean, path, [call])[0] for call in calls]
        else:
            observed = probe(lean, path, calls)
        for case, got, (want, projected) in zip(batch, observed, expected, strict=True):
            name, source, budget, graph, narrow = case
            assert got == want, (name, source.kind, budget, graph, narrow, got, want)
            verdict = got['cover_verdict']
            if verdict is not None:
                counts['certified_empty_bases' if verdict else 'certified_nonempty_bases'] += 1
            else:
                counts['without_cover_verdict'] += 1
            result = got['compiler']
            counts['model_projections' if projected else 'encode_decode'] += len(result['words'])
            branches.add(result['branch'])
            if name in ('odd-fan-9', 'odd-fan-12'):
                assert verdict is False and result['branch'] == 'tight_clauses'
                stress.append(dict(order=source.graph.nvertices, narrow=narrow, models=len(result['words'])))
    assert counts['certified_empty_bases'] > 0 and counts['certified_nonempty_bases'] > 0
    assert len(stress) == 4
    assert branches == {'below_floor', 'budget_only', 'cycles', 'empty', 'negative', 'reachability',
                        'slack_cover', 'tight_clauses', 'tight_table', 'zero'}
    return dict(cnf_requests=len(values), complete_target_inventories=len(values),
                branches=sorted(branches), odd_fan_stress=stress, **counts)


def main():
    here = Path(__file__).resolve().parent
    verify((), ('DeletionMaskCoverDispatch', 'DeletionDiscoveredMaskCover'),
           [*audit_sources(), Path(__file__).resolve(), here / 'verify_ordered_fan_dispatch.py',
            here / 'verify_fan_scan.py', here / 'verify_cycle_search.py'],
           replay, 'graph-deletion-mask-cover-dispatch-lean.json')


if __name__ == '__main__':
    main()
