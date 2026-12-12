"""Compare the directed scan's local checks and exact inventories with the Lean candidate."""

import json
from collections import Counter
from pathlib import Path

from np.families.deletion_views import _matches_shape, ports
from np.families.deletions import GraphDeletion
from np.graphs import Graph

from .lean_replay import verify
from .verify_discovered_views import graphs
from .verify_port_recognition import KIND, port_sources, seed_oracle
from .verify_signed_dispatch import audit_sources, edge_tape


FIXTURE = r'''
import DeletionPortScanConditions
import Lean.Data.Json
open NPFormal
open TightCoverBudget (Edges)
open DeletionPortParser (pairs layout proposedFan vertexName arcName checked base)

def rows {n : Nat} (raw : Edges n) : List (List Nat) := raw.map fun (a,b) => [a.val,b.val]

def inventoryProfile {n : Nat} (raw : Edges n) (k : Int) : Lean.Json :=
  if live : 0 < raw.length then
    let l := layout raw
    let name := vertexName raw
    let shape := DeletionPortRaw.checkShape l raw name (arcName raw live)
    let blocks := DeletionDiscoveredViews.cliqueView (base raw)
    let accepted := checked raw k.toNat (some blocks.owner)
    let widths := (DeletionPorts.directions (proposedFan raw)).map fun d =>
      [(DeletionPorts.origin _ d).val,(DeletionPorts.destination _ d).val,DeletionAsymmetricPorts.width l d]
    Lean.Json.arr #[Lean.toJson (rows (pairs raw)),
      Lean.toJson ((DeletionPortRaw.vertices l).map (fun v => (name v).val)),
      Lean.toJson (rows ((DeletionPortRaw.arcs l).map (DeletionPortShapeInventory.ends name))),
      Lean.toJson widths,Lean.toJson shape,Lean.toJson accepted]
  else Lean.Json.null
'''


def probe(lean, work, profiles):
    source = work / 'PortScanReplay.lean'
    source.write_text(FIXTURE + '\ndef main : IO Unit := do\n' +
                      ''.join(f'  IO.println ({call}).compress\n' for call in profiles), encoding='utf-8')
    return [json.loads(row) for row in lean('--run', source.name, timeout=180).splitlines()]


def scan(graph, pairs):
    if not pairs:
        return None
    ins = {a: i for i, (a, _) in enumerate(pairs)}
    outs = {b: i for i, (_, b) in enumerate(pairs)}
    used = set(ins) | set(outs)
    incoming = [[] for _ in range(graph.nvertices)]
    outgoing = graph.adjacency
    for a, b in graph.edges:
        incoming[b].append(a)
    vertices = [v for pair in pairs for v in pair]
    arcs = list(map(tuple, pairs))
    widths = Counter()
    for v in range(graph.nvertices):
        if v in used:
            continue
        if len(incoming[v]) != 1 or len(outgoing[v]) != 1:
            return None
        a, b = incoming[v][0], outgoing[v][0]
        i, j = outs.get(a), ins.get(b)
        if i is None or j is None or i == j:
            return None
        vertices.append(v)
        arcs.extend(((a, v), (v, b)))
        widths[i, j] += 1
    for i, (_, a) in enumerate(pairs):
        for b in outgoing[a]:
            if b not in used:
                continue
            j = ins.get(b)
            if j is None or i == j:
                return None
            arcs.append((a, b))
            widths[i, j] += 1
    return vertices, arcs, widths


def fixtures():
    yield from port_sources()
    one_way = ((0, 1), (2, 3), (1, 4), (4, 2), (1, 5), (5, 2))
    yield 'one_way_bundle', GraphDeletion(Graph(6, one_way, True), 1, KIND)
    same_pair = ((0, 1), (1, 2), (2, 0), (1, 3), (3, 0))
    yield 'same_pair_detour', GraphDeletion(Graph(4, same_pair, True), 1, KIND)


def replay(lean, work):
    small = [GraphDeletion(g, 1, KIND) for n in range(4) for g in graphs(n, True)]
    shapes = accepted = arcs = 0
    certs = {}

    def compare(source, got):
        graph = source.graph
        if not graph.edges:
            assert got is None and ports(source) is None
            return False, False, 0
        pairs, verts, tape, widths, shape, certified = got
        assert pairs == seed_oracle(graph)[2]
        assert shape == _matches_shape(graph, verts, tuple(map(tuple, tape)))
        scanned = scan(graph, pairs)
        assert shape == (scanned is not None and _matches_shape(graph, *scanned[:2]))
        if shape:
            found_vertices, found_arcs, found_widths = scanned
            assert sorted(verts) == sorted(found_vertices)
            assert sorted(map(tuple, tape)) == sorted(found_arcs)
            assert {(i, j): width for i, j, width in widths if width} == found_widths
        assert certified == (ports(source) is not None)
        return shape, certified, len(tape) if shape else 0

    for name, group in [('all digraphs through order 3', small),
                        *((name, [source]) for name, source in fixtures())]:
        print(f'Port inventories for {name}', flush=True)
        calls = [f'inventoryProfile (n:={p.graph.nvertices}) {edge_tape(p.graph.edges)} ({p.threshold})'
                 for p in group]
        for source, got in zip(group, probe(lean, work, calls), strict=True):
            shape, certified, scanned = compare(source, got)
            shapes += shape
            accepted += certified
            arcs += scanned
            if name != 'all digraphs through order 3':
                certs[name] = [shape, certified]
    assert certs['one_way_bundle'] == [True, False]
    assert certs['same_pair_detour'] == [False, False]
    assert certs['asymmetric_detour_only_ports'] == [True, True]
    return dict(raw_digraphs=len(small), certificate_cases=len(certs), complete_scan_shapes=shapes,
                accepted_certificates=accepted, reconstructed_arcs=arcs, decisions=certs)


def main():
    here = Path(__file__).resolve().parent
    verify((), ('DeletionPortShapeInventory', 'DeletionPortScanConditions'), [
        *audit_sources(), Path(__file__).resolve(), here / 'verify_discovered_views.py',
        here / 'verify_port_recognition.py', here / 'verify_normalized_ports.py',
        here / 'verify_bitmap_cover_guard.py',
    ], replay, 'graph-deletion-port-scan-conditions-lean.json')


if __name__ == '__main__':
    main()
