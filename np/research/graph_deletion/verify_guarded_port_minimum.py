"""Replay asymmetric directed-port costs, smallest layouts, and tight witnesses."""

import json
from itertools import combinations
from pathlib import Path

from np.encodings.deletion_layout import emit_cover_layout
from np.families.deletion_views import ports
from np.graphs import Graph

from .lean_replay import ROOT, verify
from .verify_bitmap_cover_guard import FIXTURE as BASE_FIXTURE, edge_tape, expected, least_widths


FIXTURE = 'import DeletionGuardedPortMinimum\n' + BASE_FIXTURE + r'''
open DeletionPorts (Direction)
open DeletionAsymmetricPorts (Layout costs)

def guardedPortState {n : Nat} {p : Fan n} (code : Nat) (d : Direction p) : Nat :=
  (code / 4^(2*d.1.val+d.2.toNat)) % 4

def guardedPortLayout {n : Nat} (p : Fan n) (code : Nat) : Layout p where
  direct d := (guardedPortState code d).testBit 0
  detours d := (guardedPortState code d) / 2

def guardedPortCases {n : Nat} (data : List (WeightedEdge n)) : Lean.Json :=
  if legal : data.all differentEnds = true then
    let p := fan data legal
    Lean.toJson ((List.range (4^(2*p.edges.length))).map fun code =>
      let candidate := guardedPortLayout p code
      Lean.Json.arr #[
        Lean.toJson (DeletionPortRaw.vertices candidate).length,
        Lean.toJson (DeletionPortRaw.arcs candidate).length,
        Lean.toJson ((List.range (n+2)).map (DeletionBitmapCoverGuard.check (costs candidate)))])
  else Lean.Json.null

def guardedPortOptimum {n : Nat} (data : List (WeightedEdge n)) (budgets : List Nat) : Lean.Json :=
  if legal : data.all differentEnds = true then
    let p := fan data legal
    Lean.toJson (budgets.map fun budget =>
      let optimum := DeletionGuardedPortMinimum.cheapest p budget
      let size := DeletionGuardedPortMinimum.sizes optimum
      Lean.Json.arr #[
        Lean.toJson size.1,
        Lean.toJson size.2,
        Lean.toJson (DeletionBitmapCoverGuard.check (costs optimum) budget),
        Lean.toJson ((List.finRange p.edges.length).map (costs optimum).width)])
  else Lean.Json.null
'''


def probe(lean, work, expressions):
    source = work / 'GuardedPortMinimumReplay.lean'
    source.write_text(FIXTURE + '\ndef main : IO Unit := do\n' +
                      ''.join(f'  IO.println ({call}).compress\n' for call in expressions), encoding='utf-8')
    return [json.loads(row) for row in lean('--run', source.name, timeout=180).splitlines()]


def base_graphs(order):
    pairs = tuple(combinations(range(order), 2))
    for mask in range(1, 1 << len(pairs)):
        yield tuple(edge for i, edge in enumerate(pairs) if mask & (1 << i))


def minimum_profile(order, base, budget):
    widths = least_widths(order, dict.fromkeys(base, 1), budget)
    detours = sum(width-1 for width in widths)
    return [2*order + 2*detours, order + 2*len(base) + 4*detours, True, widths]


def raw_inventories():
    base = ((0, 1), (0, 2), (2, 3))
    graph = Graph(4, base, False)
    budget = 2
    covers = {chosen for chosen in combinations(range(4), budget)
              if all(a in chosen or b in chosen for a, b in base)}
    for doubled, size in (({(0, 1), (2, 3)}, (12, 18)), (set(base), (14, 22))):
        layout = emit_cover_layout(graph, budget, 'directed-feedback-arc-set', doubled)
        source = layout.target
        assert (source.graph.nvertices, len(source.graph.edges)) == size
        slots = tuple(source.graph.edges.index((2*i, 2*i+1)) for i in range(graph.nvertices))
        view = ports(source)
        assert view is not None and view.original == slots and view.edges == base
        actual = {frozenset(cut) for k in range(budget+1) for cut in combinations(range(source.slots), k)
                  if source.accepts(tuple(i in cut for i in range(source.slots)))}
        assert actual == {frozenset(slots[i] for i in cover) for cover in covers}
    return len(covers)


def replay(lean, work):
    layouts = guard_cases = accepted = optima = 0
    for n in (2, 3):
        for base in base_graphs(n):
            budgets = list(range(n+2))
            tape = edge_tape(dict.fromkeys(base, 1))
            print(f'Port layouts on order {n}, base {base}', flush=True)
            candidates, minima = probe(lean, work, [
                f'guardedPortCases (n:={n}) {tape}',
                f'guardedPortOptimum (n:={n}) {tape} {budgets}',
            ])
            expected_minima = [minimum_profile(n, base, k) for k in budgets]
            assert minima == expected_minima, (n, base, minima, expected_minima)
            optima += len(minima)
            for code, observed in zip(range(4**(2*len(base))), candidates, strict=True):
                states = [(code >> (2*i)) & 3 for i in range(2*len(base))]
                detours = sum(state >> 1 for state in states)
                directs = sum(state & 1 for state in states)
                widths = [(state >> 1) + (state & 1) for state in states]
                bundles = {edge: min(widths[2*i:2*i+2]) for i, edge in enumerate(base)}
                flags = [expected(n, bundles, budget)[0] for budget in budgets]
                shape = [2*n+detours, n+directs+2*detours]
                assert observed == [*shape, flags], (n, base, code, observed, shape, flags)
                for flag, optimum in zip(flags, minima, strict=True):
                    if flag:
                        assert optimum[0] <= shape[0] and optimum[1] <= shape[1], (n, base, code, optimum)
                        accepted += 1
                layouts += 1
                guard_cases += len(flags)
    wide = (
        (4, ((0, 1), (0, 2), (2, 3)), [0, 1, 2, 3]),
        (70, ((0, 1), (0, 69)), [1, 2, (1 << 127) + 1]),
    )
    calls = [f'guardedPortOptimum (n:={n}) {edge_tape(dict.fromkeys(base, 1))} {budgets}'
             for n, base, budgets in wide]
    for actual, (n, base, budgets) in zip(probe(lean, work, calls), wide, strict=True):
        want = [minimum_profile(n, base, k) for k in budgets]
        assert actual == want, (n, base, actual, want)
        optima += len(want)
    return dict(layouts=layouts, guard_cases=guard_cases, accepted=accepted,
                attained_size_vectors=optima, raw_inventories=2, raw_tight_witnesses=raw_inventories())


def main():
    verify((), ('DeletionGuardedPortMinimum',), [
        Path(__file__).resolve(), Path(__file__).with_name('verify_bitmap_cover_guard.py'),
        ROOT/'families/deletion_views.py', ROOT/'families/independent_sets.py',
        ROOT/'families/deletions.py', ROOT/'encodings/deletion_layout.py', ROOT/'graphs.py',
    ], replay, 'graph-deletion-guarded-port-minimum-lean.json')


if __name__ == '__main__':
    main()
