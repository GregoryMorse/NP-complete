"""Check the fan assignment proof and replay the undirected scanner."""

from collections import Counter
from itertools import combinations
import json
from pathlib import Path
from unittest.mock import patch

from np.families import deletion_views
from np.families.deletions import GraphDeletion
from np.graphs import Graph

from .lean_replay import verify
from .verify_signed_dispatch import audit_sources, edge_tape


FIXTURE = r'''
import DeletionFanScanGuard
import Lean.Data.Json
open NPFormal
open TightCoverBudget (Edges)
open DeletionFanParser (neighbors coreLabels base group proposedFan names)

def rows {n : Nat} (raw : Edges n) : List (List Nat) := raw.map fun (a,b) => [a.val,b.val]

def profile {n : Nat} (raw : Edges n) (k : Int) : Lean.Json :=
  let original := coreLabels raw
  let edges := base raw
  let fan := proposedFan raw
  let labels := names raw
  let assigned := DeletionFanScanShape.assignedCheck raw
  let inventory := DeletionFanRaw.checkShape fan raw labels
  let enter := DeletionFanScanShape.scanCheck raw k.toNat
  Lean.Json.arr #[
    Lean.toJson ((List.finRange n).map fun v => (neighbors raw v).map Fin.val),
    Lean.toJson (original.map Fin.val),
    Lean.toJson (rows (edges.map fun (a,b) => (original.get a,original.get b))),
    Lean.toJson (edges.map fun e => (group raw e).map Fin.val),
    Lean.toJson ((DeletionFan.emittedVertices fan).map (Fin.val ∘ labels)),
    Lean.toJson (rows (DeletionFanRaw.namedEdges fan labels)),
    Lean.toJson (rows (DeletionFanScanInventory.normalizedEdges raw)),
    Lean.toJson assigned,Lean.toJson inventory,Lean.toJson enter,
    Lean.toJson (DeletionFanScanGuard.resultCheck raw k.toNat)]
'''


def cases():
    for n in range(6):
        edges = tuple(combinations(range(n), 2))
        for mask in range(1 << len(edges)):
            tape = tuple(edge for i, edge in enumerate(edges) if mask & (1 << i))
            yield Graph(n, tape, directed=False), 1

    tight = Graph(4, ((0, 1), (0, 2), (1, 2), (0, 3), (1, 3)), directed=False)
    slack = Graph(6, ((0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)), directed=False)
    for graph in (tight, slack):
        n = graph.nvertices
        reverse = Graph(n, tuple((n - 1 - a, n - 1 - b) for a, b in graph.edges), directed=False)
        for labels in (graph, reverse):
            for budget in (-1, 0, 1, 2, 3):
                yield labels, budget
    # Width one on each base edge, with one broken triangle at the boundary.
    for tape in (
        ((0, 1), (1, 2), (0, 3), (1, 3), (1, 4), (2, 4)),
        ((0, 1), (1, 2), (0, 3), (1, 3), (1, 4)),
    ):
        yield Graph(5, tape, directed=False), 1


def reference(graph):
    adj = graph.adjacency
    original = [v for v, row in enumerate(adj) if len(row) != 2 or any(
        v < u and len(adj[u]) == 2 and any(w in adj[u] for w in row if w != u)
        for u in row
    )]
    indices = {v: i for i, v in enumerate(original)}
    base = [(a, b) for a, b in graph.edges if a in indices and b in indices]
    groups = {edge: [] for edge in base}
    assigned = True
    for v, row in enumerate(adj):
        if v in indices:
            continue
        edge = tuple(sorted(row))
        if edge in groups:
            groups[edge].append(v)
        else:
            assigned = False
    vertices = [*original, *(v for group in groups.values() for v in group)]
    emitted = [*base, *(e for (a, b), group in groups.items() for v in group for e in ((a, v), (b, v)))]
    bundles = {(indices[a], indices[b]): len(group) for (a, b), group in groups.items()}
    return original, base, list(groups.values()), vertices, emitted, bundles, assigned


def production(source):
    shape_check = deletion_views._matches_shape
    guard_check = deletion_views._protected_cover
    shapes = []
    guards = []

    def shape(graph, vertices, emitted):
        result = shape_check(graph, vertices, emitted)
        shapes.append((list(vertices), list(emitted), result))
        return result

    def guard(p, original, bundles):
        guards.append((list(original), list(bundles.items())))
        return guard_check(p, original, bundles)

    with patch.object(deletion_views, '_matches_shape', side_effect=shape), \
            patch.object(deletion_views, '_protected_cover', side_effect=guard):
        result = deletion_views.fan(source)
    return shapes, guards, result


def compare_witnesses(source, view):
    models = set()
    for word in range(1 << source.slots):
        flags = tuple(bool(word & (1 << i)) for i in range(source.slots))
        if source.accepts(flags):
            models.add(flags)
    seen = list(view.models(source.threshold))
    assert set(seen) == models
    assert len(seen) == len(models) == view.count(source.threshold)


def probe(lean, path, batch):
    calls = (f'profile (n:={g.nvertices}) {edge_tape(g.edges)} ({k})' for g, k in batch)
    path.write_text(FIXTURE + '\ndef main : IO Unit := do\n' +
                    ''.join(f'  IO.println ({call}).compress\n' for call in calls), encoding='utf-8')
    return [json.loads(row) for row in lean('--run', path.name, timeout=180).splitlines()]


def replay(lean, work):
    values = tuple(cases())
    totals = Counter()
    path = work / 'FanScanReplay.lean'
    for offset in range(0, len(values), 96):
        batch = values[offset:offset + 96]
        for (graph, k), row in zip(batch, probe(lean, path, batch), strict=True):
            original, base, groups, vertices, emitted, bundles, assigned = reference(graph)
            enter = k >= 1 and bool(base) and all(len(graph.adjacency[v]) != 1 for v in original) and assigned
            expected = [[sorted(adjacent) for adjacent in graph.adjacency], original,
                        [list(edge) for edge in base], groups, vertices,
                        [list(edge) for edge in emitted], [sorted(edge) for edge in emitted],
                        assigned, assigned, enter]
            assert row[:-1] == expected, (graph, k, row, expected)
            totals['assigned_inputs'] += assigned
            for kind in ('feedback-vertex-set', 'odd-cycle-transversal'):
                source = GraphDeletion(graph, k, kind)
                shapes, guards, view = production(source)
                assert shapes == ([(vertices, emitted, True)] if enter else []), (source, shapes)
                assert guards == ([(original, list(bundles.items()))] if enter else []), (source, guards)
                assert (view is not None) == row[-1], (source, row)
                totals['guard_calls'] += len(guards)
                totals['production_calls'] += 1
                if view is not None:
                    assert (view.slots, view.original, view.edges) == (graph.nvertices, tuple(original), tuple(bundles))
                    assert view.free == tuple(v for v in range(graph.nvertices) if v not in original)
                    compare_witnesses(source, view)
                    totals['returned_views'] += 1
                    totals['raw_masks'] += 1 << source.slots
    assert totals['guard_calls'] > totals['returned_views'] > 0
    assert 0 < totals['assigned_inputs'] < len(values)
    return dict(graph_budget_cases=len(values), **totals)


def main():
    verify((), ('DeletionFanScan', 'DeletionFanScanShape', 'DeletionFanScanInventory', 'DeletionFanScanGuard'),
           [*audit_sources(), Path(__file__).resolve()],
           replay, 'graph-deletion-fan-scan-lean.json')


if __name__ == '__main__':
    main()
