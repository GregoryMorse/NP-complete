"""Replay ordered fan reconstruction and both signed CNF widths."""

from collections import Counter
from itertools import product
import json
from pathlib import Path

from np.families.deletions import GraphDeletion
from np.graphs import Graph

from .lean_replay import verify
from .verify_cycle_search import LEAN_KINDS
from .verify_fan_scan import cases, production, reference
from .verify_signed_dispatch import SIGNED_FIXTURE, audit_sources, edge_tape, prepare


FIXTURE = 'import DeletionFanScanDispatch\n' + SIGNED_FIXTURE + r'''
open DeletionFanScanOrder (observedBase observedGroup observedBundles)
open DeletionFanOrderedTapes (observedVertexTape observedEdgeTape)
open DeletionFanScanDispatch (observedView)

def rawRows {n : Nat} (raw : Edges n) : List (List Nat) := raw.map (fun e => [e.1.val,e.2.val])

def orderedFan {n : Nat} (raw : Edges n) (k : Int) : Lean.Json :=
  let baseTape := observedBase raw
  let found := (observedView raw k.toNat).map fun fields =>
    let original : List (Fin n) := fields.1
    let edges : List (Nat × Nat) := fields.2
    let free := (List.finRange n).filter (fun v => !original.contains v)
    Lean.Json.mkObj [("slots",Lean.toJson n),("original",Lean.toJson (original.map Fin.val)),
      ("edges",Lean.toJson (edges.map (fun e => [e.1,e.2]))),("free",Lean.toJson (free.map Fin.val))]
  Lean.Json.arr #[Lean.toJson (rawRows baseTape),
    Lean.toJson (baseTape.map (fun e => (observedGroup raw e).map Fin.val)),
    Lean.toJson ((observedVertexTape raw).map Fin.val),Lean.toJson (rawRows (observedEdgeTape raw)),
    Lean.toJson ((observedBundles raw).map (fun entry => [entry.1.1,entry.1.2,entry.2])),Lean.toJson found]

def orderedSigned {n : Nat} (kind : Kind) (raw : Edges n) (k : Int)
    (budget : BudgetRequest) (graph : GraphRequest) (narrow : Bool) (probe : Probe)
    (clean : raw.all (fun e => decide (e.1 ≠ e.2)) = true) (simple : raw.Nodup)
    (ordered : kind = .forest → raw.all (fun e => decide (e.1 < e.2)) = true) : Lean.Json :=
  let shape := cleanGraph kind raw clean simple ordered
  signedData kind raw shape k narrow probe (DeletionFanScanDispatch.compile kind raw shape k budget graph narrow)
'''

KINDS = ('feedback-vertex-set', 'odd-cycle-transversal')


def probe(lean, path, calls):
    path.write_text(FIXTURE + '\ndef main : IO Unit := do\n' +
                    ''.join(f'  IO.println ({call}).compress\n' for call in calls), encoding='utf-8')
    return [json.loads(row) for row in lean('--run', path.name, timeout=180).splitlines()]


def replay_tapes(lean, work):
    values = tuple(cases())
    counts = Counter()
    path = work / 'OrderedFanTapes.lean'
    for offset in range(0, len(values), 96):
        batch = values[offset:offset+96]
        calls = (f'orderedFan (n:={graph.nvertices}) {edge_tape(graph.edges)} ({k})' for graph, k in batch)
        for (graph, k), row in zip(batch, probe(lean, path, calls), strict=True):
            original, base, groups, vertices, emitted, bundles, _ = reference(graph)
            bundle_rows = [[a, b, count] for (a, b), count in bundles.items()]
            assert row[:-1] == [list(map(list, base)), groups, vertices, list(map(list, emitted)), bundle_rows]
            counts['vertex_entries'] += len(vertices)
            counts['edge_entries'] += len(emitted)
            for kind in KINDS:
                shapes, guards, view = production(GraphDeletion(graph, k, kind))
                if shapes:
                    assert guards == [(original, list(bundles.items()))]
                    assert shapes == [(vertices, emitted, True)]
                    counts['guard_calls'] += 1
                    counts['guard_bundles'] += len(bundles)
                expected = None if view is None else dict(
                    slots=view.slots, original=list(view.original), edges=list(map(list, view.edges)), free=list(view.free))
                assert row[-1] == expected, (graph, k, kind, row[-1], expected)
                counts['view_comparisons'] += 1
                counts['accepted_views'] += view is not None
    return dict(graph_budget_cases=len(values), **counts)


def compiler_cases():
    tight = Graph(4, ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3)), directed=False)
    slack = Graph(6, ((0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)), directed=False)
    for name, graph, k in (('tight', tight, 1), ('slack', slack, 2)):
        for kind, budget, strategy, narrow in product(
            KINDS, ('auto', 'direct', 'unary', 'binary'), ('auto', 'cycles', 'reachability'), (False, True)
        ):
            yield name, GraphDeletion(graph, k, kind), budget, strategy, narrow

    below = Graph(6, ((0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5)), directed=False)
    cycle = Graph(5, ((0, 1), (1, 2), (2, 3), (3, 4), (0, 4)), directed=False)
    triangle = ((0, 1), (0, 2), (1, 2))
    spokes = tuple((endpoint, satellite) for i, edge in enumerate(triangle)
                   for satellite in (3 + 2*i, 4 + 2*i) for endpoint in edge)
    triangle_fan = Graph(9, triangle + spokes, directed=False)
    square = ((0, 1), (0, 3), (1, 2), (2, 3))
    spokes = tuple((endpoint, 4+i) for i, edge in enumerate(square) for endpoint in edge)
    protected_fan = Graph(8, square + spokes, directed=False)
    empty = Graph(0, (), directed=False)
    path = Graph(3, ((0, 1), (1, 2)), directed=False)
    for name, graph, k, strategy in (
        ('negative', tight, -1, 'auto'), ('zero', tight, 0, 'auto'), ('below-floor', below, 1, 'auto'),
        ('empty', empty, 1, 'auto'), ('budget-only', path, 1, 'auto'), ('protected-fan', protected_fan, 2, 'auto'),
        ('cycles', cycle, 1, 'cycles'), ('reachability', cycle, 1, 'reachability'),
    ):
        for kind, narrow in product(KINDS, (False, True)):
            yield name, GraphDeletion(graph, k, kind), 'auto', strategy, narrow
    for narrow in (False, True):
        # The nine-vertex odd-mode evaluator exceeds this audit's memory cap.
        yield 'tight-triangle', GraphDeletion(triangle_fan, 2, KINDS[0]), 'auto', 'auto', narrow


def replay_compiler(lean, work):
    values = tuple(compiler_cases())
    checks = Counter()
    branches = set()
    for offset in range(0, len(values), 4):
        batch = values[offset:offset+4]
        calls, expected = [], []
        for _, source, budget, graph, narrow in batch:
            _, want, projected = prepare(source, budget, graph, narrow)
            sample = (f'(.images {[(u, v) for u, v, _ in want["words"]]})' if projected else
                      f'(.masks {list(range(1 << source.slots))})')
            calls.append(f'orderedSigned (n:={source.graph.nvertices}) .{LEAN_KINDS[source.kind]} '
                         f'{edge_tape(source.graph.edges)} ({source.threshold}) .{budget} .{graph} '
                         f'{str(narrow).lower()} {sample} (by decide) (by decide) (by decide)')
            expected.append((want, projected))
        path = work / 'OrderedFanCompiler.lean'
        if any(case[1].slots >= 8 for case in batch):
            observed = [probe(lean, path, [call])[0] for call in calls]
        else:
            observed = probe(lean, path, calls)
        for case, got, (want, projected) in zip(batch, observed, expected, strict=True):
            assert got == want, (case[0], case[1].kind, case[2:], [key for key in want if got.get(key) != want[key]])
            checks['model_projections' if projected else 'encode_decode'] += len(want['words'])
            branches.add(want['branch'])
    assert branches == {'negative', 'empty', 'zero', 'budget_only', 'below_floor', 'tight_table',
                        'tight_clauses', 'slack_cover', 'cycles', 'reachability'}
    return dict(cnf_requests=len(values), complete_target_inventories=len(values),
                branches=sorted(branches), **checks)


def replay(lean, work):
    return dict(tapes=replay_tapes(lean, work), compiler=replay_compiler(lean, work))


def main():
    here = Path(__file__).resolve().parent
    verify((), ('DeletionFanScanOrder', 'DeletionFanOrderedTapes', 'DeletionFanScanDispatch'),
           [*audit_sources(), Path(__file__).resolve(), here / 'verify_fan_scan.py', here / 'verify_cycle_search.py'],
           replay, 'graph-deletion-ordered-fan-dispatch-lean.json')


if __name__ == '__main__':
    main()
