"""Replay the bitmask clique partitioner and its validation guard."""

import json
from itertools import combinations, product
from pathlib import Path

from np.families.deletion_views import CoverView, _checked_clique_blocks, checked_clique_partition
from np.families.independent_sets import clique_partition

from .lean_replay import ROOT, verify
from .verify_discovered_views import graphs
from .verify_signed_dispatch import edge_tape


FIXTURE = r'''
import DeletionBitmapCheck
import Lean.Data.Json

open NPFormal
open TightCoverBudget (Edges)
open DeletionBitmapCliques (labels rowWord)

def allPairs (n : Nat) : Edges n :=
  let vertices := List.finRange n
  (vertices.flatMap fun a => vertices.map fun b => (a,b)).filter (fun (a,b) => decide (a<b))

def edgeSets (n : Nat) : List (Edges n) :=
  let all := (allPairs n).zipIdx
  (List.range (2^(all.length))).map (fun bits =>
    all.filterMap fun (edge,j) => if bits.testBit j then some edge else none)

def masksFor {n : Nat} (edges : Edges n) (active : Nat) : List Nat :=
  DeletionBitmapCliques.scan (rowWord (DeletionGreedyCliques.edgeBool edges)) (labels n active) []

def generatedReplay (n : Nat) : Lean.Json :=
  Lean.toJson ((edgeSets n).map DeletionBitmapCheck.checkedPartition)

def partialReplay (n : Nat) : Lean.Json :=
  Lean.toJson ((edgeSets n).flatMap (fun edges =>
    (List.range (2^n)).map (fun active => masksFor edges active)))

def blockLists (radix : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | size+1 => (List.range radix).flatMap (fun v => (blockLists radix size).map (v::·))

def checkedRows {n : Nat} (edges : Edges n) (proposed : List Nat) : Option (List Nat) :=
  let row := rowWord (DeletionGreedyCliques.edgeBool edges)
  if DeletionBitmapCheck.checkFrom row 0 proposed then
    some ((List.finRange n).map (fun v => DeletionBitmapCliques.containing v proposed))
  else none

def guardReplay (n : Nat) : Lean.Json :=
  let inputs := (List.range (min 4 (n+2))).flatMap (blockLists (2^n+2))
  Lean.toJson ((edgeSets n).flatMap (fun edges => inputs.map (checkedRows edges)))

def wideReplay {n : Nat} (edges : Edges n) (active : Nat) : Lean.Json :=
  Lean.Json.arr #[Lean.toJson (DeletionBitmapCheck.checkedPartition edges),
    Lean.toJson (masksFor edges active)]
'''


def probe(lean, work, expressions):
    path = work / 'BitmapCliqueReplay.lean'
    path.write_text(FIXTURE + '\ndef main : IO Unit := do\n' +
                    ''.join(f'  IO.println ({call}).compress\n' for call in expressions), encoding='utf-8')
    output = lean('--run', path.name, timeout=180)
    return [json.loads(row) for row in output.splitlines()]


def conflicts(n, edges):
    return CoverView(n, tuple(range(n)), tuple(edges)).conflicts


def generated(adj):
    parts, blocks = checked_clique_partition(adj)
    return [list(parts), blocks]


def check(got, expected, context):
    for index, (seen, want) in enumerate(zip(got, expected, strict=True)):
        assert seen == want, (context, index, seen, want)
    return len(expected)


def replay(lean, work):
    generated_cases = partial_cases = guards = accepted_guards = 0
    for n in range(6):
        rows = [conflicts(n, graph.edges) for graph in graphs(n)]
        calls = [f'generatedReplay {n}']
        if n <= 4:
            calls.append(f'partialReplay {n}')
        if n <= 3:
            calls.append(f'guardReplay {n}')
        print(f'Bitmask partitions and guards on order {n}', flush=True)
        got = probe(lean, work, calls)
        generated_cases += check(got[0], [generated(adj) for adj in rows], ('generated', n))
        if n <= 4:
            expected = [list(clique_partition(adj, mask)) for adj in rows for mask in range(1 << n)]
            partial_cases += check(got[1], expected, ('partial', n))
        if n <= 3:
            proposals = [words for size in range(min(4, n+2))
                         for words in product(range((1 << n)+2), repeat=size)]
            expected = [_checked_clique_blocks(adj, words) for adj in rows for words in proposals]
            guards += check(got[2], expected, ('guards', n))
            accepted_guards += sum(row is not None for row in expected)
    wide = (
        (70, tuple((v, 69-v) for v in range(35)), (1 << 69) | 3),
        (128, (), (1 << 127) | 1),
        (12, tuple(combinations(range(12), 2)), (1 << 11) | 9),
    )
    calls = [f'wideReplay (n:={n}) {edge_tape(edges)} {active}' for n, edges, active in wide]
    expected = []
    for n, edges, active in wide:
        adj = conflicts(n, edges)
        expected.append([generated(adj), list(clique_partition(adj, active))])
    wide_cases = check(probe(lean, work, calls), expected, 'wide')
    return dict(generated_partitions=generated_cases, partial_partitions=partial_cases,
                guard_inputs=guards, accepted_guards=accepted_guards,
                rejected_guards=guards-accepted_guards, wide_graphs=wide_cases)


def main():
    here = Path(__file__).resolve().parent
    verify((), ('DeletionBitmapCliques', 'DeletionBitmapCheck'),
           [Path(__file__).resolve(), here/'verify_discovered_views.py',
            here/'verify_signed_dispatch.py', here/'verify_fallback_cnf.py',
            ROOT/'families/independent_sets.py', ROOT/'families/deletion_views.py', ROOT/'graphs.py'],
           replay, 'graph-deletion-bitmap-cliques-lean.json')


if __name__ == '__main__':
    main()
