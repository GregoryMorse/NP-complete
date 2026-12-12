"""Replay clique and cover discovery directly from normalized graph labels."""

import json
from itertools import combinations
from pathlib import Path

from np.families.deletion_views import checked_clique_partition, cover_view
from np.families.deletions import GraphDeletion
from np.graphs import Graph

from .lean_replay import verify
from .verify_signed_dispatch import SIGNED_FIXTURE, audit_sources, edge_tape, fixtures, prepare
from .verify_cycle_search import LEAN_KINDS


FIXTURE = 'import DeletionDiscoveredViews\n' + SIGNED_FIXTURE + r'''
def discoverPairs (n : Nat) (directed : Bool) : Edges n :=
  let vs := List.finRange n
  (vs.flatMap fun a => vs.map fun b => (a,b)).filter fun (a,b) =>
    if directed then decide (a≠b) else decide (a<b)

def discoverEdges (n : Nat) (directed : Bool) (mask : Nat) : Edges n :=
  (discoverPairs n directed).zipIdx.filterMap fun (edge,j) =>
    if mask.testBit j then some edge else none

def discoverPartitions (n : Nat) : Lean.Json :=
  Lean.toJson ((List.range (2^(discoverPairs n false).length)).map fun mask =>
    let edges := discoverEdges n false mask
    let groups := DeletionGreedyCliques.partition edges
    let owner := DeletionGreedyCliques.owner edges
    (groups.map DeletionGreedyCliques.word,(List.finRange n).map fun v => (owner v).val))

def describeDiscovered {W : Type} {s k : Nat} (view : DeletionSignedCNF.CoverView W s k) : Lean.Json :=
  let labels := (List.finRange view.order).map (fun i => (view.core i).val)
  let edges := view.edges.map fun (a,b) => [a.val,b.val]
  let groups := view.partition.map fun part =>
    (List.finRange part.blocks).map fun group =>
      DeletionGreedyCliques.word ((List.finRange view.order).filter fun v => decide (part.owner v=group))
  Lean.Json.mkObj [("original",Lean.toJson labels),("edges",Lean.toJson edges),("groups",Lean.toJson groups)]

def discoverView {n : Nat} (kind : Kind) (edges : Edges n) (k : Int) : Lean.Json :=
  if clean : edges.all (fun e => decide (e.1≠e.2))=true then
    if simple : edges.Nodup then
      if ordered : kind=.forest → edges.all (fun e => decide (e.1<e.2))=true then
        let shape := cleanGraph kind edges clean simple ordered
        Lean.toJson ((DeletionDiscoveredViews.discover edges k.toNat kind shape).map describeDiscovered)
      else Lean.Json.null
    else Lean.Json.null
  else Lean.Json.null

def discoverSweep (n : Nat) (kind : Kind) : Lean.Json :=
  let directed := decide (kind=.directedVertex ∨ kind=.directedArc)
  let bounds : List Int := if directed then [1] else (List.range (n+3)).map (fun k => Int.ofNat k-1)
  Lean.toJson ((List.range (2^(discoverPairs n directed).length)).flatMap fun mask =>
    let edges := discoverEdges n directed mask
    bounds.map fun k => discoverView kind edges k)

def discoverSigned {n : Nat} (kind : Kind) (es : Edges n) (k : Int)
    (budget : BudgetRequest) (graph : GraphRequest) (narrow : Bool) (probe : Probe)
    (clean : es.all (fun e => decide (e.1≠e.2))=true) (simple : es.Nodup)
    (ordered : kind=.forest → es.all (fun e => decide (e.1<e.2))=true) : Lean.Json :=
  let shape := cleanGraph kind es clean simple ordered
  let output := DeletionDiscoveredViews.compile kind es shape k budget graph narrow
  signedData kind es shape k narrow probe output
'''


def graphs(n, directed=False):
    pairs = ([(a, b) for a in range(n) for b in range(n) if a != b]
             if directed else list(combinations(range(n), 2)))
    for mask in range(1 << len(pairs)):
        yield Graph(n, tuple(e for j, e in enumerate(pairs) if mask & (1 << j)), directed)


def partition(graph):
    rows = [0] * graph.nvertices
    for a, b in graph.edges:
        rows[a] |= 1 << b
        rows[b] |= 1 << a
    groups, blocks = checked_clique_partition(rows)
    return [list(groups), [groups.index(b) for b in blocks]]


def metadata(source):
    view = cover_view(source)
    if view is None:
        return None
    groups, _ = checked_clique_partition(view.conflicts)
    return dict(original=list(view.original), edges=list(map(list, view.edges)), groups=list(groups))


def probe(lean, work, name, expressions):
    path = work / f'{name}.lean'
    path.write_text(FIXTURE + '\ndef main : IO Unit := do\n' +
                    ''.join(f'  IO.println ({call}).compress\n' for call in expressions), encoding='utf-8')
    output = lean('--run', path.name, timeout=180)
    try:
        return list(map(json.loads, output.splitlines()))
    except json.JSONDecodeError as error:
        raise RuntimeError(f'{path.name} did not emit JSON records:\n{output[:3000]}') from error


def sweep(lean, work):
    partitions, views, accepted = 0, 0, 0
    for n in range(6):
        print(f'First-fit partitions on order {n}', flush=True)
        want = [partition(graph) for graph in graphs(n)]
        got, = probe(lean, work, 'PartitionSweep', [f'discoverPartitions {n}'])
        for mask, (observed, expected) in enumerate(zip(got, want, strict=True)):
            assert observed == expected, (n, mask, observed, expected)
        partitions += len(want)
    for kind in ('feedback-vertex-set', 'odd-cycle-transversal',
                 'directed-feedback-vertex-set', 'directed-feedback-arc-set'):
        directed = kind.startswith('directed-')
        for n in range(4 if directed else 5):
            print(f'Cover views for {kind} on order {n}', flush=True)
            bounds = [1] if directed else range(-1, n+2)
            sources = [GraphDeletion(graph, k, kind) for graph in graphs(n, directed) for k in bounds]
            got, = probe(lean, work, 'CoverSweep', [f'discoverSweep {n} .{LEAN_KINDS[kind]}'])
            for source, observed in zip(sources, got, strict=True):
                want = metadata(source)
                assert observed == want, (source, observed, want)
                accepted += want is not None
            views += len(sources)
    return dict(partitions=partitions, views=views, accepted_views=accepted)


def output_checks(lean, work):
    cases = []
    for name, source, budget, graph, narrow in fixtures():
        if budget not in ('auto', 'unary') or graph == 'cycles':
            continue
        cases.append((name, source, budget, graph, narrow))
    stats = dict(cnf_requests=0, complete_target_inventories=0, encode_decode=0, model_projections=0, branches=set())
    for start in range(0, len(cases), 4):
        batch = cases[start:start+4]
        print(f'Raw discovery CNF requests {start+1}-{start+len(batch)} of {len(cases)}', flush=True)
        calls, expected = [], []
        for _, source, budget, graph, narrow in batch:
            _, want, projected = prepare(source, budget, graph, narrow)
            p = (f'(.images {[(a,b) for a,b,_ in want["words"]]})' if projected else
                 f'(.masks {list(range(1 << source.slots))})')
            edges = edge_tape(source.graph.edges)
            calls.append(f'discoverSigned (n:={source.graph.nvertices}) .{LEAN_KINDS[source.kind]} {edges} '
                         f'({source.threshold}) .{budget} .{graph} {str(narrow).lower()} {p} '
                         '(by decide) (by decide) (by decide)')
            expected.append((want, projected))
        if any(case[1].slots > 10 for case in batch):
            observed = [probe(lean, work, 'RawSignedOutputs', [call])[0] for call in calls]
        else:
            observed = probe(lean, work, 'RawSignedOutputs', calls)
        for case, (want, projected), got in zip(batch, expected, observed, strict=True):
            assert got == want, (case[0], case[1].kind, [key for key in want if got.get(key) != want[key]])
            stats['cnf_requests'] += 1
            stats['complete_target_inventories'] += 1
            stats['model_projections' if projected else 'encode_decode'] += len(want['words'])
            stats['branches'].add(want['branch'])
    assert stats['branches'] == {
        'negative', 'empty', 'zero', 'budget_only', 'below_floor', 'tight_table',
        'tight_clauses', 'slack_cover', 'cycles', 'reachability',
    }
    stats['branches'] = sorted(stats['branches'])
    return stats


def replay(lean, work):
    return dict(**sweep(lean, work), **output_checks(lean, work))


def main():
    verify((), ('DeletionGreedyCliques', 'DeletionDiscoveredViews'),
           [*audit_sources(), Path(__file__).resolve()], replay, 'graph-deletion-discovered-views-lean.json')


if __name__ == '__main__':
    main()
