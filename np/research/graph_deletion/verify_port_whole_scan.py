"""Check the ordered port scan, its local tests, and its exact inventory."""

import json
from pathlib import Path

from np.families.deletion_views import _matches_shape, ports
from np.graphs import Graph

from .lean_replay import verify
from .verify_port_recognition import seed_oracle
from .verify_port_scan_conditions import fixtures, scan
from .verify_signed_dispatch import audit_sources, edge_tape


FIXTURE = r'''
import DeletionPortWholeScanCheck
import Lean.Data.Json
open NPFormal
open TightCoverBudget (Edges)
open DeletionPortParser (pairs layout vertexName arcName checked base)
open DeletionPortWholeScan (scanVertices scanArcs)
open DeletionPortWholeScanCheck (roleCheck inventoryCheck scanCheck)

def rows {n : Nat} (raw : Edges n) : List (List Nat) := raw.map fun (a,b) => [a.val,b.val]

def describeScan {n : Nat} (raw : Edges n) : Lean.Json :=
  let vs := scanVertices raw
  let es := scanArcs raw
  Lean.Json.arr #[Lean.toJson (rows (pairs raw)),Lean.toJson (vs.map Fin.val),Lean.toJson (rows es),
    Lean.toJson (roleCheck raw),Lean.toJson (inventoryCheck raw vs es)]

def scanSweep (n first count : Nat) : Lean.Json :=
  let possible := ((List.finRange n).flatMap fun a => (List.finRange n).map fun b => (a,b)).filter
    (fun (a,b) => decide (a ≠ b))
  Lean.toJson ((List.range count).map fun offset =>
    describeScan (possible.zipIdx.filterMap fun (edge,j) =>
      if (first+offset).testBit j then some edge else none))

def certifiedScan {n : Nat} (raw : Edges n) (k : Int) : Lean.Json :=
  let scans := describeScan raw
  if live : 0 < raw.length then
    let shape := DeletionPortRaw.checkShape (layout raw) raw (vertexName raw) (arcName raw live)
    let owner := some (DeletionDiscoveredViews.cliqueView (base raw)).owner
    Lean.Json.arr #[scans,Lean.toJson shape,Lean.toJson (scanCheck raw),Lean.toJson (checked raw k.toNat owner)]
  else Lean.Json.arr #[scans,Lean.Json.null,Lean.toJson (scanCheck raw),Lean.toJson false]
'''


def probe(lean, work, lines):
    target = work / 'WholePortScanReplay.lean'
    target.write_text(FIXTURE + '\ndef main : IO Unit := do\n' +
                      ''.join(f'  IO.println ({call}).compress\n' for call in lines), encoding='utf-8')
    return [json.loads(row) for row in lean('--run', target.name, timeout=180).splitlines()]


def compare(graph, observed):
    pairs, vs, es, roles, inventory = observed
    assert pairs == seed_oracle(graph)[2], graph
    arcs = list(map(tuple, es))
    assert inventory == _matches_shape(graph, vs, arcs), graph
    expected = scan(graph, pairs) if graph.nvertices else ([], [], {})
    assert roles == (expected is not None), graph
    if roles:
        assert vs == expected[0] and arcs == expected[1], (graph, vs, arcs, expected)
    return roles, roles and inventory


def raw_replay(lean, work):
    total = valid_roles = complete = 0
    for n in range(5):
        print(f'Whole port scans on all directed graphs of order {n}', flush=True)
        possible = tuple((a, b) for a in range(n) for b in range(n) if a != b)
        size = 1 << len(possible)
        for start in range(0, size, 512):
            count = min(512, size-start)
            got, = probe(lean, work, [f'scanSweep {n} {start} {count}'])
            for mask, record in zip(range(start, start+count), got, strict=True):
                graph = Graph(n, tuple(e for j, e in enumerate(possible) if mask >> j & 1), True)
                roles, shape = compare(graph, record)
                total += 1
                valid_roles += roles
                complete += shape
    return dict(raw_digraphs=total, scans_with_valid_roles=valid_roles, complete_raw_tapes=complete)


def fixture_replay(lean, work):
    cases = {}
    counted_arcs = 0
    for name, source in fixtures():
        graph = source.graph
        print(f'Whole port scan certificate for {name}', flush=True)
        call = f'certifiedScan (n:={graph.nvertices}) {edge_tape(graph.edges)} ({source.threshold})'
        (scan_record, parser_shape, check, accepted), = probe(lean, work, [call])
        _, shape = compare(graph, scan_record)
        assert shape == check
        if parser_shape is not None:
            assert parser_shape == check, name
        assert accepted == (ports(source) is not None), name
        cases[name] = [check, accepted]
        counted_arcs += len(scan_record[2]) if check else 0
    assert cases['one_way_bundle'] == [True, False]
    assert cases['same_pair_detour'] == [False, False]
    assert cases['asymmetric_detour_only_ports'] == [True, True]
    return dict(certificate_cases=len(cases), matching_fixture_arcs=counted_arcs, decisions=cases)


def replay(lean, work):
    return dict(**raw_replay(lean, work), **fixture_replay(lean, work))


def main():
    here = Path(__file__).resolve().parent
    verify((), ('DeletionPortWholeScan', 'DeletionPortWholeScanConverse', 'DeletionPortWholeScanCheck'), [
        *audit_sources(), Path(__file__).resolve(), here / 'verify_port_scan_conditions.py',
        here / 'verify_discovered_views.py', here / 'verify_port_recognition.py',
        here / 'verify_normalized_ports.py', here / 'verify_bitmap_cover_guard.py',
    ], replay, 'graph-deletion-port-whole-scan-lean.json')


if __name__ == '__main__':
    main()
