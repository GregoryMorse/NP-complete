"""Check canonical port labels, arc slots, and independently counted raw inventories."""

import json
from itertools import combinations, product
from pathlib import Path

from np.encodings.deletion_layout import emit_cover_layout
from np.graphs import Graph

from .lean_replay import ROOT, verify
from .verify_bitmap_cover_guard import FIXTURE as BASE_FIXTURE, edge_tape, least_widths
from .verify_guarded_port_minimum import raw_inventories


FIXTURE = 'import DeletionPortEmission\n' + BASE_FIXTURE + r'''
open DeletionAsymmetricPorts (Layout)
open DeletionPortEmission (raw arcID vertexRank)

def emittedProfile {n : Nat} {p : Fan n} (l : Layout p) : Lean.Json :=
  Lean.Json.arr #[
    Lean.toJson (DeletionPortRaw.vertices l).length,
    Lean.toJson ((raw l).map fun (a,b) => (a.val,b.val)),
    Lean.toJson ((List.finRange n).map fun i => (arcID l (.internal i)).val),
    Lean.toJson (DeletionPortRaw.checkShape l (raw l) (vertexRank l).encode (arcID l))]

def emitted {n : Nat} (data : List (WeightedEdge n)) : Lean.Json :=
  if legal : data.all differentEnds = true then
    let p := fan data legal
    emittedProfile (⟨fun _ => true, fun d => p.width d.1 - 1⟩ : Layout p)
  else Lean.Json.null

def emittedMinimum {n : Nat} (data : List (WeightedEdge n)) (budget : Nat) : Lean.Json :=
  if legal : data.all differentEnds = true then
    emittedProfile (DeletionPortEmission.cachedCheapest (fan data legal) budget)
  else Lean.Json.null
'''


def probe(lean, work, profiles):
    source = work / 'PortEmissionReplay.lean'
    source.write_text(FIXTURE + '\ndef main : IO Unit := do\n' +
                      ''.join(f'  IO.println ({call}).compress\n' for call in profiles), encoding='utf-8')
    return [json.loads(row) for row in lean('--run', source.name, timeout=180).splitlines()]


def compare(raw, order, base, widths, budget):
    doubled = {edge for edge, width in zip(base, widths, strict=True) if width == 2}
    emitted = emit_cover_layout(Graph(order, tuple(base), False), budget, 'directed-feedback-arc-set', doubled)
    graph = emitted.target.graph
    raw_order, raw_arcs, slots, certified = raw
    arcs = tuple(tuple(a) for a in raw_arcs)
    assert certified and raw_order == graph.nvertices
    assert tuple(sorted(arcs)) == graph.edges
    incident_slots = tuple(arcs[i] for i in slots)
    assert incident_slots == tuple(graph.edges[i] for i in emitted.core_slots)
    return len(arcs)


def replay(lean, work):
    layouts = arcs = 0
    for order in range(5):
        print(f'Port emission through order {order}', flush=True)
        profiles = []
        for choices in product(range(3), repeat=order*(order-1)//2):
            data = {edge: count for edge, count in zip(combinations(range(order), 2), choices, strict=True) if count}
            profiles.append(data)
        for start in range(0, len(profiles), 96):
            group = profiles[start:start + 96]
            expressions = [f'emitted (n:={order}) {edge_tape(data)}' for data in group]
            for result, data in zip(probe(lean, work, expressions), group, strict=True):
                arcs += compare(result, order, data, data.values(), 0)
                layouts += 1
    minima = ((4, ((0, 1), (0, 2), (2, 3)), 2), (4, ((0, 1), (2, 3)), 1),
              (3, ((0, 1), (0, 2), (1, 2)), 2), (70, ((0, 1), (0, 69)), 1))
    for n, base, k in minima:
        print(f'Port minimum on order {n}, base {base}, budget {k}', flush=True)
        result, = probe(lean, work, [f'emittedMinimum (n:={n}) {edge_tape(dict.fromkeys(base, 1))} {k}'])
        widths = least_widths(n, dict.fromkeys(base, 1), k)
        assert all(w in (1, 2) for w in widths)
        arcs += compare(result, n, base, widths, k)
    return dict(layouts=layouts, minimum_layouts=len(minima), arc_slots=arcs,
                raw_inventories=2, tight_witnesses_per_inventory=raw_inventories())


def main():
    here = Path(__file__).resolve().parent
    verify((), ('DeletionPortEmission',), [
        Path(__file__).resolve(), here / 'verify_bitmap_cover_guard.py', here / 'verify_guarded_port_minimum.py',
        ROOT / 'encodings/deletion_layout.py', ROOT / 'families/deletions.py', ROOT / 'families/deletion_views.py',
        ROOT / 'families/independent_sets.py', ROOT / 'graphs.py',
    ], replay, 'graph-deletion-port-emission-lean.json')


if __name__ == '__main__':
    main()
