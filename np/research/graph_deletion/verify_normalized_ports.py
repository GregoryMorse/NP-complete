"""Replay sorted arc slots and the certified signed port-to-CNF route."""

import json
from itertools import combinations, product
from pathlib import Path

from np.encodings.deletion_layout import emit_cover_layout
from np.families.deletions import GraphDeletion
from np.graphs import Graph

from .lean_replay import verify
from .verify_bitmap_cover_guard import least_widths
from .verify_signed_dispatch import SIGNED_FIXTURE, audit_sources, edge_tape, prepare


KIND = 'directed-feedback-arc-set'

FIXTURE = 'import DeletionNormalizedPortCNF\n' + SIGNED_FIXTURE + r'''
open DeletionPortNormalization (normalized arcName masks)
open DeletionAsymmetricPorts (Layout)
open DeletionFan (Fan)

theorem increasingBase {n : Nat} {es : Edges n} (ordered : es.all (fun e => decide (e.1<e.2)) = true) :
    ∀ e ∈ es, e.1 < e.2 :=
  fun e mem => of_decide_eq_true (List.all_eq_true.mp ordered e mem)

def baseFan {n : Nat} (es : Edges n) (ordered : es.all (fun e => decide (e.1<e.2)) = true) : Fan n :=
  ⟨es,fun _ => 1,fun e mem => Fin.ne_of_lt (increasingBase ordered e mem)⟩

def bundled {n : Nat} (p : Fan n) (doubled : Nat) : Layout p :=
  ⟨fun _ => true,fun d => (doubled.testBit d.1.val).toNat⟩

def arcRows {n : Nat} (edges : Edges n) : List (List Nat) :=
  edges.map fun (a,b) => [a.val,b.val]

def normalizedSlots {n : Nat} (es : Edges n) (doubled : Nat)
    (ordered : es.all (fun e => decide (e.1<e.2)) = true) : Lean.Json :=
  let l := bundled (baseFan es ordered) doubled
  let name := arcName l
  Lean.Json.arr #[Lean.toJson (DeletionPortRaw.vertices l).length,
    Lean.toJson (arcRows (DeletionPortEmission.raw l)),Lean.toJson (arcRows (normalized l)),
    Lean.toJson ((DeletionPortRaw.arcs l).map fun a => (name a).val),
    Lean.toJson ((List.finRange n).map fun i => (name (.internal i)).val)]

def normalizedMasks {n : Nat} (es : Edges n) (doubled : Nat) (unique : es.Nodup)
    (ordered : es.all (fun e => decide (e.1<e.2)) = true) : Lean.Json :=
  let l := bundled (baseFan es ordered) doubled
  let codec := masks l unique (increasingBase ordered)
  Lean.toJson ((List.range (2^(DeletionPortEmission.raw l).length)).map fun code =>
    let image := codec.encode (fun i => code.testBit i.val)
    [pack image,pack (codec.decode image)])

def compiledPorts {n : Nat} (es : Edges n) (k : Int) (budget : BudgetRequest) (graph : GraphRequest)
    (narrow : Bool) (probe : Probe) (unique : es.Nodup)
    (ordered : es.all (fun e => decide (e.1<e.2)) = true) : Lean.Json :=
  let p := baseFan es ordered
  let l := DeletionPortEmission.cachedCheapest p k.toNat
  let shape := DeletionNormalizedPortCNF.clean l unique (increasingBase ordered)
  let chosen := DeletionNormalizedPortCNF.compile p unique (increasingBase ordered) k budget graph narrow
  Lean.Json.arr #[Lean.toJson (DeletionPortRaw.vertices l).length, Lean.toJson (arcRows (normalized l)),
    signedData .directedArc (normalized l) shape k narrow probe chosen]
'''


def probe(lean, work, name, expressions):
    fixture = work / f'{name}.lean'
    fixture.write_text(FIXTURE + '\ndef main : IO Unit := do\n' +
                       ''.join(f'  IO.println ({call}).compress\n' for call in expressions), encoding='utf-8')
    return [json.loads(row) for row in lean('--run', fixture.name, timeout=180).splitlines()]


def compare_slots(got, base, doubled):
    count, original, normalized, positions, designated = got
    target = emit_cover_layout(base, 0, KIND, doubled)
    assert count == target.target.graph.nvertices
    assert tuple(map(tuple, normalized)) == target.target.graph.edges
    assert tuple(designated) == target.core_slots
    assert sorted(positions) == list(range(len(normalized)))
    assert [normalized[i] for i in positions] == original
    return len(positions)


def slot_checks(lean, work):
    layouts = slots = 0
    for order in range(5):
        print(f'Normalized port slot checks on order {order}', flush=True)
        profiles = []
        for choices in product(range(3), repeat=order*(order-1)//2):
            data = [(edge, width) for edge, width in zip(combinations(range(order), 2), choices, strict=True) if width]
            graph = Graph(order, tuple(edge for edge, _ in data), False)
            doubled = {edge for edge, width in data if width == 2}
            mask = sum(1 << i for i, edge in enumerate(graph.edges) if edge in doubled)
            profiles.append((graph, doubled, f'normalizedSlots (n:={order}) {edge_tape(graph.edges)} {mask} (by decide)'))
        for start in range(0, len(profiles), 96):
            group = profiles[start:start+96]
            for got, (graph, doubled, _) in zip(probe(lean, work, 'NormalizedSlots', [p[2] for p in group]), group, strict=True):
                slots += compare_slots(got, graph, doubled)
                layouts += 1
    got, = probe(lean, work, 'NormalizedMasks', ['normalizedMasks (n:=2) [(0,1)] 1 (by decide) (by decide)'])
    original = ((0, 1), (2, 3), (1, 2), (1, 4), (4, 2), (3, 0), (3, 5), (5, 0))
    ranks = {edge: i for i, edge in enumerate(sorted(original))}
    expected = [[sum(1 << ranks[edge] for j, edge in enumerate(original) if code >> j & 1), code]
                for code in range(1 << len(original))]
    assert got == expected
    return dict(layouts=layouts, arc_slots=slots, complete_mask_round_trips=len(expected))


def expected_source(base, k):
    widths = least_widths(base.nvertices, dict.fromkeys(base.edges, 1), max(0, k)) if base.edges else ()
    if all(width <= 2 for width in widths):
        doubles = {edge for edge, width in zip(base.edges, widths, strict=True) if width == 2}
        graph = emit_cover_layout(base, 0, KIND, doubles).target.graph
    else:
        order = 2*base.nvertices
        arcs = [(2*i, 2*i+1) for i in range(base.nvertices)]
        for (a, b), width in zip(base.edges, widths, strict=True):
            for u, v in ((a, b), (b, a)):
                start, end = 2*u+1, 2*v
                arcs.append((start, end))
                for _ in range(width-1):
                    arcs.extend(((start, order), (order, end)))
                    order += 1
        graph = Graph(order, tuple(arcs), True)
    return GraphDeletion(graph, k, KIND)


def signed_checks(lean, work):
    path = ((0, 1), (0, 2), (2, 3))
    instances = ((0, (), 0), (1, (), 1), (4, path, -1), (4, path, 0), (4, path, 1),
                 (4, path, 2), (2, ((0, 1),), 1), (2, ((0, 1),), 2))
    requests = images = round_trips = 0
    branches = set()
    for n, edges, k in instances:
        base = Graph(n, edges, False)
        source = expected_source(base, k)
        recipes = ('auto', 'direct', 'unary', 'binary') if k == 2 and n == 2 else ('auto',)
        print(f'Normalized ports to CNF on order {n}, base {edges}, budget {k}', flush=True)
        for budget, narrow in product(recipes, (False, True)):
            graph = 'reachability'
            _, want, projected = prepare(source, budget, graph, narrow)
            if projected:
                witness = f'(.images {[(a,b) for a,b,_ in want["words"]]})'
            else:
                supplied = list(dict.fromkeys([a for a,_,_ in want['words']] + [0, (1 << source.slots)-1]))
                witness = f'(.masks {supplied})'
            call = (f'compiledPorts (n:={n}) {edge_tape(edges)} ({k}) .{budget} .{graph} '
                    f'{str(narrow).lower()} {witness} (by decide) (by decide)')
            got, = probe(lean, work, 'NormalizedSigned', [call])
            assert got[0] == source.graph.nvertices and tuple(map(tuple, got[1])) == source.graph.edges
            assert got[2] == want, (n, edges, k, budget, narrow, [key for key in want if got[2].get(key) != want[key]])
            requests += 1
            if projected:
                images += len(want['words'])
            else:
                round_trips += len(want['words'])
            branches.add(want['branch'])
    return dict(cnf_requests=requests, complete_target_inventories=requests,
                witness_round_trips=round_trips, model_projections=images, branches=sorted(branches))


def replay(lean, work):
    return dict(**slot_checks(lean, work), **signed_checks(lean, work))


def main():
    here = Path(__file__).resolve().parent
    verify((), ('DeletionPortNormalization', 'DeletionNormalizedPortCNF'), [
        *audit_sources(), Path(__file__).resolve(), here / 'verify_bitmap_cover_guard.py',
    ], replay, 'graph-deletion-normalized-port-cnf-lean.json')


if __name__ == '__main__':
    main()
