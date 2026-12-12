"""Verify first-occurrence palette orbits and normalized optimality."""

import json
from itertools import combinations

from np.families.coloring import Coloring
from np.graphs import Graph
from np.lab import oracle_models
from np.optimality.memory import limit_memory, peak_memory
from np.research.lean_checked_replay import checked_build

from .verify_coloring import LOCAL, ROOT, RECEIPT as COLORING


RECEIPT = 'results/ranked-choice-fifteen-normalized-lean.json'
NAMESPACE = 'AuditedRankedChoiceNormalized'
DECLARATIONS = tuple('NPFormal.' + name for name in (
    'ThreeColorOrbits.secondVertex', 'ThreeColorOrbits.canonical',
    'ThreeColorOrbits.nonconstantOrbit', 'ThreeColorOrbits.hasPaletteOrbit',
    'ThreeColorOrbits.count_with_edge', 'ThreeColorOrbits.edgeless_labeled_count',
    'ThreeColorOrbits.edgeless_formula', 'ThreeColorOrbits.edgeless_not_divisible',
    'RankedFifteenNormalizedMinimum.labeled_count', 'RankedFifteenNormalizedMinimum.exact_minimum',
    'RankedFifteenNormalizedMinimum.strict_minimum', 'RankedFifteenNormalizedMinimum.exact_count',
    'RankedFifteenNormalizedMinimum.strict_count',
))

PROGRAM = '''
import RankedFifteenNormalizedMinimum
import Lean.Data.Json
namespace AuditedRankedChoiceNormalized
open Lean NPFormal ThreeColorWords ThreeColorOrbits
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0

def graph (n : Nat) (edges : List (Nat × Nat)) : Graph :=
  ⟨n,fun u v => edges.contains (min u.val v.val,max u.val v.val),fun u v => by
    rw [Nat.min_comm,Nat.max_comm]⟩

def orbitData (g : Graph) : List Json :=
  if h : ∃ u v : Fin g.n,u.val<v.val ∧ g.adjacent u v=true then
    let hn : 0<g.n := by obtain ⟨u,_,_,_⟩ := h; exact Nat.zero_lt_of_lt u.isLt
    let e := hasPaletteOrbit g hn (fun w => by
      obtain ⟨u,v,lt,edge⟩ := h
      exact colored_nonconstant hn w u v (fun eq => by subst v; exact Nat.lt_irrefl _ lt) edge)
    (labeledEnumeration g).values.map fun raw =>
      let out := e.encode raw
      Json.arr #[toJson (List.ofFn raw.val |>.map Fin.val),
        toJson (List.ofFn out.1.val |>.map Fin.val),toJson out.2.val,
        toJson (List.ofFn (e.decode out).val |>.map Fin.val)]
  else []

def sample (n : Nat) (edges : List (Nat × Nat)) : IO Unit := do
  let g := graph n edges
  let words := (normalizedEnumeration g).values.map (fun w => (List.ofFn w.val).map Fin.val)
  IO.println (Json.mkObj [("n",toJson n),("edges",toJson (edges.map (fun (u,v) => [u,v]))),
    ("raw",toJson (count g)),("normalized",toJson (normalizedCount g)),
    ("words",toJson words),("orbits",toJson (orbitData g))]).compress

end AuditedRankedChoiceNormalized
'''


def fixtures():
    for n in range(5):
        pairs = tuple(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            yield n, tuple(edge for i, edge in enumerate(pairs) if mask >> i & 1)
    yield 5, ()
    yield 6, ()
    yield 5, ((0,1),(0,4),(1,2),(2,3),(3,4))
    yield 6, ((3,4),(4,5))


def check(n, edges, row, stats):
    assert row['n'] == n and row['edges'] == list(map(list, edges))
    graph = Graph(n, edges, False)
    raw = set(oracle_models(Coloring(graph, 3, kind='3-coloring')))
    norm = set(oracle_models(Coloring(graph, 3, kind='normalized-3-coloring')))
    assert row['raw'] == len(raw) and row['normalized'] == len(norm)
    assert set(map(tuple, row['words'])) == norm
    tags = {w: set() for w in norm}
    seen = set()
    for word, normalized, tag, back in row['orbits']:
        word, normalized, back = tuple(word), tuple(normalized), tuple(back)
        assert word == back and word in raw and word not in seen
        by_order = {}
        assert normalized == tuple(by_order.setdefault(c, len(by_order)) for c in word)
        assert normalized in tags and 0 <= tag < 6 and tag not in tags[normalized]
        tags[normalized].add(tag)
        seen.add(word)
    if edges:
        assert seen == raw and all(group == set(range(6)) for group in tags.values())
        stats['edge_profiles'] += 1
    else:
        assert not row['orbits'] and len(norm) % 3
        if n:
            assert 3**n + 3 == 6*len(norm)
        else:
            assert len(norm) == 1
        stats['edgeless_profiles'] += 1
    stats['normalized_witnesses'] += len(norm)
    stats['labeled_roundtrips'] += len(seen)


def main():
    memory = limit_memory(1450)
    stats = dict(edge_profiles=0, edgeless_profiles=0, normalized_witnesses=0, labeled_roundtrips=0)
    roots = tuple(dict.fromkeys(ROOT/'research'/name for name in (
        'ranked_choices', 'color_tables', 'tsp', 'long_walks', 'mixed_radix', 'set_matching',
        'clique_partitions', *LOCAL, 'exact_cover_columns/formal',
    )))
    samples = list(fixtures())
    with checked_build(ROOT, modules=('RankedFifteenNormalizedMinimum',),
                       inputs=('research/ranked_choices/verify_color_orbits.py',),
                       receipts=(COLORING,), local_roots=roots, namespace=NAMESPACE,
                       generated=PROGRAM, declarations=DECLARATIONS) as (replay, metadata):
        rows = replay(f'import {NAMESPACE}\nopen {NAMESPACE}', [
            f'  sample {n} {list(edges)}' for n, edges in samples
        ], 12)
        for (n, edges), row in zip(samples, rows, strict=True):
            check(n, edges, row, stats)
    report = dict(successful=True, scope='Simple undirected target graph sizes for '
                  'normalized three-colorings with count 15*2^b or any strict integer multiple. '
                  'Full first-occurrence palette orbit proof, including the edgeless case.',
                  replay=stats, memory=memory, peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT/RECEIPT).write_text(json.dumps(report, indent=2, sort_keys=True)+'\n', encoding='utf-8')
    print(stats, flush=True)


if __name__ == '__main__':
    main()
