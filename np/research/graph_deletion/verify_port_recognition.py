"""Replay arbitrary directed seed scans and the certified port recognizer."""

import json
from itertools import combinations, product
from pathlib import Path

from np.encodings.deletion_layout import emit_cover_layout
from np.families.deletion_views import ports
from np.families.deletions import GraphDeletion
from np.graphs import Graph

from .lean_replay import ROOT, verify
from .verify_normalized_ports import KIND, expected_source
from .verify_signed_dispatch import audit_sources, edge_tape
from .verify_slack_cnf import cases as slack_cases


FIXTURE = r'''
import DeletionPortRecognition
import Lean.Data.Json
open NPFormal
open TightCoverBudget (Edges)
open DeletionPortParser (initialStep pairs base layout checked arcName)

def rows {n : Nat} (raw : Edges n) : List (List Nat) := raw.map fun (a,b) => [a.val,b.val]

def seedCase {n : Nat} (raw : Edges n) : Lean.Json :=
  let candidates := DeletionPortSeeds.proposals raw (List.finRange n)
  let seeds := (List.finRange n).foldl (initialStep raw) (some [])
  let recovered := pairs raw
  Lean.Json.arr #[Lean.toJson (rows candidates),Lean.toJson (seeds.map rows),
    Lean.toJson (rows recovered),Lean.toJson (rows (pairs raw.reverse))]

def seedSweep (n first count : Nat) : Lean.Json :=
  let possible := ((List.finRange n).flatMap fun a => (List.finRange n).map fun b => (a,b)).filter
    (fun (a,b) => decide (a ≠ b))
  Lean.toJson ((List.range count).map fun offset =>
    seedCase (possible.zipIdx.filterMap fun (edge,j) =>
      if (first+offset).testBit j then some edge else none))

def portProfile {n : Nat} (raw : Edges n) (k : Int) : Lean.Json :=
  let blocks := DeletionDiscoveredViews.cliqueView (base raw)
  let owner := some blocks.owner
  if ok : checked raw k.toNat owner = true then
    let live := DeletionPortParser.nonempty_of_checked raw k.toNat owner ok
    let names := arcName raw live
    Lean.Json.arr #[Lean.toJson ((List.finRange (pairs raw).length).map fun i => (names (.internal i)).val),
      Lean.toJson (rows (base raw))]
  else Lean.Json.null
'''


def probe(lean, work, name, expressions):
    target = work / f'{name}.lean'
    target.write_text(FIXTURE + '\ndef main : IO Unit := do\n' +
                      ''.join(f'  IO.println ({call}).compress\n' for call in expressions), encoding='utf-8')
    return [json.loads(row) for row in lean('--run', target.name, timeout=180).splitlines()]


def seed_oracle(graph):
    outgoing = graph.adjacency
    incoming = tuple(sum(v in row for row in outgoing) for v in range(graph.nvertices))
    proposed = [(a, row[0]) for a, row in enumerate(outgoing) if len(row) == 1 and incoming[a] != 1]
    if any(incoming[b] != 1 or len(outgoing[b]) == 1 for _, b in proposed):
        return [list(map(list, proposed)), None, [], []]
    occupied = {v for pair in proposed for v in pair}
    assert len(occupied) == 2*len(proposed)
    found = list(proposed)
    for parent, exit_port in proposed:
        for entry in outgoing[exit_port]:
            if entry in occupied or incoming[entry] != 1 or len(outgoing[entry]) != 1:
                continue
            child_exit, = outgoing[entry]
            if child_exit in occupied or incoming[child_exit] != 1 or outgoing[child_exit] != (parent,):
                continue
            found.append((entry, child_exit))
            occupied.update((entry, child_exit))
    result = list(map(list, sorted(found)))
    seeds = list(map(list, proposed))
    return [seeds, seeds, result, result]


def seed_checks(lean, work):
    graphs = rejected = extended = port_layouts = 0
    for order in range(5):
        print(f'Port seed scans on all directed graphs of order {order}', flush=True)
        possible = tuple((a, b) for a in range(order) for b in range(order) if a != b)
        size = 1 << len(possible)
        for start in range(0, size, 512):
            count = min(512, size-start)
            outcomes, = probe(lean, work, 'SeedSweep', [f'seedSweep {order} {start} {count}'])
            for mask, got in zip(range(start, start+count), outcomes, strict=True):
                graph = Graph(order, tuple(e for j, e in enumerate(possible) if mask >> j & 1), True)
                assert got == seed_oracle(graph), (order, graph.edges, got)
                graphs += 1
                rejected += got[1] is None
                extended += got[1] is not None and len(got[2]) > len(got[1])

    for order in range(5):
        print(f'Port seed scans on emitted bases of order {order}', flush=True)
        profiles = []
        possible = tuple(combinations(range(order), 2))
        for choices in product(range(3), repeat=len(possible)):
            edges = tuple(e for e, value in zip(possible, choices, strict=True) if value)
            doubled = {e for e, value in zip(possible, choices, strict=True) if value == 2}
            graph = emit_cover_layout(Graph(order, edges, False), 0, KIND, doubled).target.graph
            profiles.append(graph)
        for start in range(0, len(profiles), 96):
            group = profiles[start:start+96]
            calls = [f'seedCase (n:={g.nvertices}) {edge_tape(g.edges)}' for g in group]
            for got, graph in zip(probe(lean, work, 'SeedLayouts', calls), group, strict=True):
                assert got == seed_oracle(graph), (order, graph.edges, got)
                port_layouts += 1
                extended += got[1] is not None and len(got[2]) > len(got[1])
    assert extended and rejected
    return dict(raw_digraphs=graphs, rejected_seed_scans=rejected, scans_with_pendants=extended,
                emitted_layouts=port_layouts)


def port_sources():
    path = Graph(4, ((0, 1), (0, 2), (2, 3)), False)
    pair = Graph(2, ((0, 1),), False)
    yield 'empty', GraphDeletion(Graph(0, (), True), 1, KIND)
    yield 'no_base', GraphDeletion(Graph(2, ((0, 1),), True), 1, KIND)
    yield 'no_seed', emit_cover_layout(pair, 1, KIND, set()).target
    yield 'unseeded_below_floor', expected_source(Graph(4, ((0, 1), (2, 3)), False), 1)
    yield 'pendants', expected_source(path, 1)
    tight = expected_source(path, 2)
    yield 'tight', tight
    yield 'negative', GraphDeletion(tight.graph, -1, KIND)
    yield 'zero', GraphDeletion(tight.graph, 0, KIND)
    yield 'thin_above_floor', GraphDeletion(tight.graph, 3, KIND)
    yield 'slack', expected_source(pair, 2)
    yield 'wide_pair_tight', expected_source(pair, 1)
    g = tight.graph
    yield 'missing_detour', GraphDeletion(Graph(g.nvertices, g.edges[:-1], True), 2, KIND)
    yield 'extra_arc', GraphDeletion(Graph(g.nvertices, g.edges + ((0, 2),), True), 2, KIND)
    yield 'unused_vertex', GraphDeletion(Graph(g.nvertices+1, g.edges, True), 2, KIND)
    for label, source in slack_cases():
        if label == 'asymmetric_detour_only_ports':
            yield label, source


def certificate_checks(lean, work):
    accepted = checked = cases = 0
    decisions = {}
    for name, source in port_sources():
        print(f'Raw port certificates for {name}', flush=True)
        graph = source.graph
        call = f'portProfile (n:={graph.nvertices}) {edge_tape(graph.edges)} ({source.threshold})'
        got, = probe(lean, work, 'PortCertificate', [call])
        view = ports(source)
        expected = [list(view.original), list(map(list, view.edges))] if view is not None else None
        assert got == expected, (name, got, expected)
        cases += 1
        decisions[name] = view is not None
        if view is None:
            continue
        accepted += 1
        for size in range(min(source.threshold, source.slots)+1):
            for chosen in combinations(range(source.slots), size):
                cut = set(chosen)
                meets = all(view.original[a] in cut or view.original[b] in cut for a, b in view.edges)
                assert source.accepts(tuple(j in cut for j in range(source.slots))) == meets, (name, chosen)
                checked += 1
    assert decisions['pendants'] and decisions['tight'] and decisions['slack']
    assert not decisions['no_seed'] and not decisions['unseeded_below_floor']
    assert not decisions['thin_above_floor'] and not decisions['unused_vertex']
    return dict(certificate_cases=cases, accepted_certificates=accepted, checked_raw_masks=checked, decisions=decisions)


def replay(lean, work):
    return dict(**seed_checks(lean, work), **certificate_checks(lean, work))


def main():
    verify((), ('DeletionPortSeeds', 'DeletionPortRecognition'), [
        *audit_sources(), Path(__file__).resolve(), ROOT / 'encodings/deletion_layout.py',
        Path(__file__).with_name('verify_normalized_ports.py'), Path(__file__).with_name('verify_bitmap_cover_guard.py'),
    ], replay, 'graph-deletion-port-recognition-lean.json')


if __name__ == '__main__':
    main()
