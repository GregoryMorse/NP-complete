"""Replay the count events and capture the ordered bundles sent to the Python guard."""

import json
from collections import Counter
from itertools import combinations
from pathlib import Path
from unittest.mock import patch

from np.families import deletion_views
from np.families.deletions import GraphDeletion
from np.graphs import Graph

from .lean_replay import verify
from .verify_port_whole_scan import compare
from .verify_port_scan_conditions import fixtures as port_fixtures, scan
from .verify_signed_dispatch import audit_sources, edge_tape


FIXTURE = r'''
import DeletionPortReturnedView
import Lean.Data.Json
open NPFormal
open TightCoverBudget (Edges)
open DeletionPortParser (pairs)
open DeletionPortReturnedView (Description observedView describe reverseCheck)

def rows {n : Nat} (raw : Edges n) : List (List Nat) := raw.map fun (a,b) => [a.val,b.val]

def payload (value : Description) : Lean.Json :=
  Lean.Json.mkObj [("slots",Lean.toJson value.slots),("original",Lean.toJson value.original),
    ("edges",Lean.toJson value.edges),("free",Lean.toJson value.free)]

def profile {n : Nat} (raw : Edges n) (k : Int)
    (distinct : raw.Nodup) (noLoops : raw.all (fun e => decide (e.1 ≠ e.2)) = true) : Lean.Json :=
  let clean : DeletionFallbackCNF.Clean .directedArc raw :=
    ⟨DeletionCycleIncidence.loop_test raw noLoops,distinct,fun h => by cases h⟩
  let scanned := DeletionPortWholeScan.scanVertices raw
  let emitted := DeletionPortWholeScan.scanArcs raw
  let shape := DeletionPortWholeScanCheck.scanCheck raw
  let taps := if shape then rows (DeletionPortEvents.events raw) else []
  let bundles := if shape then
    (DeletionPortBundles.observedBundles raw).map (fun ((i,j),copies) => [i.val,j.val,copies]) else []
  let found := (DeletionDiscoveredViews.ports raw clean k.toNat).map (payload ∘ describe)
  let seen := (observedView raw k.toNat).map payload
  Lean.Json.arr #[Lean.Json.arr #[Lean.toJson (rows (pairs raw)),Lean.toJson (scanned.map Fin.val),
    Lean.toJson (rows emitted),Lean.toJson (DeletionPortWholeScanCheck.roleCheck raw),
    Lean.toJson (DeletionPortWholeScanCheck.inventoryCheck raw scanned emitted)],
    Lean.toJson taps,Lean.toJson bundles,Lean.toJson (reverseCheck raw),Lean.toJson found,Lean.toJson seen]
'''


def probe(lean, work, entries):
    path = work / 'PortReturnedViewReplay.lean'
    path.write_text(FIXTURE + '\ndef main : IO Unit := do\n' +
                    ''.join(f'  IO.println ({call}).compress\n' for call in entries), encoding='utf-8')
    return [json.loads(row) for row in lean('--run', path.name, timeout=180).splitlines()]


def fixtures():
    for label, source in port_fixtures():
        yield label, source
        if label not in ('tight', 'slack', 'asymmetric_detour_only_ports'):
            continue
        graph = source.graph
        n = graph.nvertices
        for variant, sigma in (('reversed', tuple(reversed(range(n)))), ('shifted', tuple((i+3) % n for i in range(n)))):
            relabeled = Graph(n, tuple((sigma[a], sigma[b]) for a, b in graph.edges), True)
            yield f'{label}_{variant}', GraphDeletion(relabeled, source.threshold, source.kind)


def increment_order(graph, pairs):
    if not graph.nvertices:
        return []
    vertices, tape, counted = scan(graph, pairs)
    start = len(pairs)
    split = start + 2*(len(vertices)-2*start)
    exits = {b: i for i, (_, b) in enumerate(pairs)}
    entries = {a: i for i, (a, _) in enumerate(pairs)}
    detours = [(exits[tape[i][0]], entries[tape[i+1][1]]) for i in range(start, split, 2)]
    direct = [(exits[a], entries[b]) for a, b in tape[split:]]
    ordered = detours + direct
    assert Counter(ordered) == counted
    return ordered


def production(source):
    entry = deletion_views._protected_cover
    calls = []

    def capture(p, original, bundles):
        calls.append((list(original), [[a, b, copies] for (a, b), copies in bundles.items()]))
        return entry(p, original, bundles)

    with patch.object(deletion_views, '_protected_cover', side_effect=capture):
        view = deletion_views.ports(source)
    assert len(calls) <= 1
    return view, calls[0] if calls else None


def brute_witnesses(source, view):
    expected = set()
    checked = 0
    for size in range(min(source.threshold, source.slots)+1):
        for selected in combinations(range(source.slots), size):
            cut = set(selected)
            mask = tuple(i in cut for i in range(source.slots))
            if source.accepts(mask):
                expected.add(mask)
            checked += 1
    models = list(view.models(source.threshold))
    assert len(models) == len(expected) == view.count(source.threshold)
    assert set(models) == expected
    return checked, len(expected)


def replay(lean, work):
    total = observed = accepted = increments = bundled = checked_masks = 0
    decisions = {}
    ordinary_counts = {}
    for name, source in fixtures():
        print(f'Port return and bundle arguments for {name}', flush=True)
        graph = source.graph
        call = (f'profile (n:={graph.nvertices}) {edge_tape(graph.edges)} ({source.threshold}) '
                '(by decide) (by decide)')
        (scan_data, events, bundles, reversed_keys, returned, modeled), = probe(lean, work, [call])
        _, shape = compare(graph, scan_data)
        view, call_args = production(source)
        expected = None if view is None else dict(slots=view.slots, original=list(view.original),
            edges=list(map(list, view.edges)), free=list(view.free))
        assert expected == returned == modeled, (name, expected, returned, modeled)
        if shape:
            counts = increment_order(graph, scan_data[0])
            assert events == list(map(list, counts)), name
            width = Counter(counts)
            assert reversed_keys == all((j, i) in width for i, j in width), name
            want = [[i, j, min(width[i, j], width[j, i])] for i, j in sorted(width) if i < j]
            assert bundles == want, (name, bundles, want)
            increments += len(counts)
        if call_args is not None:
            assert shape and reversed_keys and bundles, name
            slots = [graph.edges.index(tuple(edge)) for edge in scan_data[0]]
            assert call_args == (slots, bundles), (name, call_args, (slots, bundles))
            bundled += len(bundles)
            observed += 1
        if view is not None:
            assert call_args is not None
            accepted += 1
            checked, count = brute_witnesses(source, view)
            checked_masks += checked
            ordinary_counts[name] = count
        total += 1
        decisions[name] = (shape, call_args is not None, expected is not None)
    assert decisions['one_way_bundle'] == (True, False, False)
    assert decisions['thin_above_floor'] == (True, True, False)
    assert decisions['asymmetric_detour_only_ports'] == (True, True, True)
    return dict(graph_budget_cases=total, actual_guard_calls=observed, returned_views=accepted,
                checked_increments=increments, checked_guard_bundles=bundled, checked_raw_masks=checked_masks,
                ordinary_counts=ordinary_counts, decisions=decisions)


def main():
    here = Path(__file__).resolve().parent
    verify((), ('DeletionPortEvents', 'DeletionPortBundles', 'DeletionPortReturnedView'), [
        *audit_sources(), Path(__file__).resolve(), here / 'verify_port_whole_scan.py',
        here / 'verify_port_scan_conditions.py', here / 'verify_discovered_views.py',
        here / 'verify_port_recognition.py', here / 'verify_normalized_ports.py',
        here / 'verify_bitmap_cover_guard.py',
    ], replay, 'graph-deletion-port-returned-view-lean.json')


if __name__ == '__main__':
    main()
