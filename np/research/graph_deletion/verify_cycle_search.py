"""Replay bounded cycle scanning, subsumption, and the cutoff fallback."""

from itertools import combinations, permutations
import json
from pathlib import Path

from np.encodings.deletion_cnf import cycle_clauses
from np.families.deletion_views import cover_view
from np.families.deletions import GraphDeletion, KINDS
from np.graphs import Graph
from np.transforms.deletions import deletion_to_cnf

from .check_tight_cover import target_census
from .lean_replay import ROOT, verify
from .verify_obstruction_optimum import cases as obstruction_cases
from .verify_tight_cnf import code, sat_words


LEAN_KINDS = dict(zip(KINDS, ('forest', 'directedVertex', 'directedArc', 'odd'), strict=True))


FIXTURE = r'''
import DeletionCycleCNF
import DeletionCycleStack
import Lean.Data.Json
open NPFormal NPFormal.DeletionCycleSearch NPFormal.DeletionCycleGraph NPFormal.DeletionCycleCNF

def report {n : Nat} (kind : Kind) (es : Edges n) (ticks : Option Nat) : Lean.Json :=
  let rows := (cycleRows kind es).map (List.map (List.map Fin.val))
  let bounds := ticks.map fun k =>
    [(enumerate (adjacency kind es) kind (k-1)).isSome,
     (enumerate (adjacency kind es) kind k).isSome]
  let stack := DeletionCycleStack.run (expand (adjacency kind es) kind)
    (limit n es.length) (DeletionCycleStack.frames (adjacency kind es))
  Lean.Json.mkObj [("rows",Lean.toJson rows),("bounds",Lean.toJson bounds),
    ("stackSame",Lean.toJson (decide (stack=rawRows kind es))),
    ("limit",Lean.toJson (limit n es.length))]
'''


def oracle(p):
    """Count every edge examination using a permutation inventory of legal open paths."""
    graph = p.graph
    arc_ids = {pair: i for i, pair in enumerate(graph.edges)}
    if not graph.directed:
        arc_ids.update({(b, a): i for i, (a, b) in enumerate(graph.edges)})
    degree = [0]*graph.nvertices
    for a, _ in arc_ids:
        degree[a] += 1

    rows = set()
    steps = 0
    for root in range(graph.nvertices):
        later = range(root+1, graph.nvertices)
        for size in range(len(later)+1):
            for suffix in permutations(later, size):
                path = (root, *suffix)
                links = tuple(zip(path, path[1:]))
                if any(arc not in arc_ids for arc in links):
                    continue
                close = path[-1], root
                steps += degree[path[-1]]
                if len(path) < (2 if graph.directed else 3) or close not in arc_ids:
                    continue
                if p.kind == 'odd-cycle-transversal' and len(path) % 2 == 0:
                    continue
                row = (arc_ids[arc] for arc in (*links, close)) if p.arcs else path
                rows.add(frozenset(row))
    minimal = {r for r in rows if not any(q < r for q in rows)}
    return steps, sorted((tuple(sorted(r)) for r in minimal), key=lambda r: (len(r), r))


def cases():
    yield from obstruction_cases()
    edges = tuple(combinations(range(4), 2))
    for mask in range(1 << len(edges)):
        graph = Graph(4, tuple(e for i, e in enumerate(edges) if mask & (1 << i)), directed=False)
        for kind in (KINDS[0], KINDS[3]):
            yield GraphDeletion(graph, 4, kind)
    for kind in KINDS:
        directed = kind.startswith('directed-')
        pairs = permutations(range(7), 2) if directed else combinations(range(7), 2)
        edges = tuple(pair for pair in pairs if not (directed and pair == (0, 1)))
        yield GraphDeletion(Graph(7, edges, directed), 2, kind)


def command(p, steps):
    graph = p.graph
    es = ','.join(f'({a},{b})' for a, b in graph.edges)
    kind = LEAN_KINDS[p.kind]
    cap = max(64, 4*(graph.nvertices+len(graph.edges)+1)**2)
    boundary = f'(some {steps})' if steps <= cap else 'none'
    return f'report (n:={graph.nvertices}) .{kind} [{es}] {boundary}'


def compare(p, steps, rows, result):
    graph = p.graph
    limit = max(64, 4*(graph.nvertices+len(graph.edges)+1)**2)
    assert result['limit'] == limit
    assert result['stackSame']
    python = cycle_clauses(graph, p.kind)
    complete = steps <= limit
    if complete:
        assert python == tuple(rows)
        assert result['rows'] == list(map(list, rows))
        assert result['bounds'] == [steps == 0, True]
        clauses = [[i+1 for i in row] for row in rows]
        raw = target_census(p, independent=True)
        assert sat_words(p.slots, clauses) == {code(w) for w in raw}
    else:
        assert python is result['rows'] is result['bounds'] is None
        assert cover_view(p) is None and not p.accepts((False,)*p.slots)
        requested_cycles = deletion_to_cnf(p, width_three=True, graph_encoding='cycles')
        reachability = deletion_to_cnf(p, width_three=True, graph_encoding='reachability')
        assert requested_cycles.target == reachability.target
    return dict(kind=p.kind, vertices=graph.nvertices, edges=len(graph.edges), examinations=steps,
                limit=limit, completed=complete, clauses=len(rows) if complete else None)


def replay(lean, work):
    fixtures = tuple((p, *oracle(p)) for p in cases())
    probe = work / 'CycleSearchFixture.lean'
    checks = []
    for start in range(0, len(fixtures), 20):
        batch = fixtures[start:start+20]
        calls = ''.join(f'  IO.println ({command(p, steps)}).compress\n' for p, steps, _ in batch)
        probe.write_text(FIXTURE + '\ndef main : IO Unit := do\n' + calls, encoding='utf-8')
        reports = map(json.loads, lean('--run', probe.name).splitlines())
        checks.extend(compare(*case, observed) for case, observed in zip(batch, reports, strict=True))
    return dict(profiles=len(checks), complete_censuses=sum(x['completed'] for x in checks),
                cutoff_profiles=sum(not x['completed'] for x in checks), checks=checks)


def main():
    here = Path(__file__).resolve().parent
    dependencies = ('DeletionLogic', 'DeletionClauseLogic', 'DeletionBlockerOptimum', 'DeletionObstructionOptimum')
    selected = ('DeletionBoundedSearch', 'DeletionCycleSearch', 'DeletionCycleGraph', 'DeletionCycleStack',
                'DeletionCyclePrune', 'DeletionCycleCNF')
    inputs = [Path(__file__).resolve(), here / 'verify_obstruction_optimum.py',
              here / 'verify_tight_cnf.py', here / 'check_tight_cover.py']
    inputs.extend(ROOT / name for name in (
        'encodings/deletion_cnf.py', 'encodings/logic.py', 'encodings/cardinality.py',
        'families/deletions.py', 'families/deletion_views.py', 'encodings/binary_domains.py',
        'graphs.py', 'circuits.py', 'transforms/deletions.py',
    ))
    verify(dependencies, selected, inputs, replay, 'graph-deletion-cycle-search-lean.json')


if __name__ == '__main__':
    main()
