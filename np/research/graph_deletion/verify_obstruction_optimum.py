"""Verify helper-free lower bounds for the graph-deletion obstruction clauses."""

from itertools import combinations, permutations
import json
from pathlib import Path

from np.encodings.deletion_cnf import cycle_clauses
from np.families.deletions import GraphDeletion, KINDS
from np.graphs import Graph

from .check_tight_cover import target_census
from .lean_replay import ROOT, verify
from .verify_tight_cnf import code, sat_words


FIXTURE = r'''
import DeletionObstructionOptimum
import Lean.Data.Json
open NPFormal

def report {n : Nat} (gs : DeletionBlockerOptimum.Supports n) : List (List Int) :=
  (DeletionObstructionOptimum.clauses gs).map fun row =>
    row.map fun l => if l.positive then Int.ofNat (l.var.val+1) else -Int.ofNat (l.var.val+1)
'''


def cases():
    for kind in KINDS:
        directed = kind.startswith('directed-')
        for n in range(4):
            edges = tuple(permutations(range(n), 2) if directed else combinations(range(n), 2))
            for mask in range(1 << len(edges)):
                g = Graph(n, tuple(e for i, e in enumerate(edges) if mask & (1 << i)), directed)
                k = len(g.edges) if kind == 'directed-feedback-arc-set' else n
                yield GraphDeletion(g, k, kind)
    for kind in KINDS:
        directed = kind.startswith('directed-')
        g = Graph(5, ((0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 2), (2, 0)), directed)
        k = len(g.edges) if kind == 'directed-feedback-arc-set' else 5
        yield GraphDeletion(g, k, kind)


def replay(lean, work):
    all_cases = [(p, cycle_clauses(p.graph, p.kind)) for p in cases()]
    fixture = work / 'ObstructionFixture.lean'
    records = []
    for start in range(0, len(all_cases), 24):
        batch = all_cases[start:start+24]
        calls = []
        for p, rows in batch:
            assert rows is not None
            assert all(tuple(sorted(set(row))) == row for row in rows)
            sets = tuple(map(frozenset, rows))
            assert all(not a <= b for i, a in enumerate(sets) for j, b in enumerate(sets) if i != j)
            text = json.dumps(rows)
            calls.append(f'  IO.println (Lean.toJson (report (n:={p.slots}) {text})).compress\n')
        fixture.write_text(FIXTURE + '\ndef main : IO Unit := do\n' + ''.join(calls), encoding='utf-8')
        reports = map(json.loads, lean('--run', fixture.name).splitlines())
        for (p, rows), observed in zip(batch, reports, strict=True):
            assert observed == [[i+1 for i in row] for row in rows]
            target = sat_words(p.slots, observed)
            raw = target_census(p, independent=True)
            assert target == {code(w) for w in raw}
            records.append(dict(kind=p.kind, vertices=p.graph.nvertices, edges=len(p.graph.edges), slots=p.slots,
                                clauses=len(rows), literals=sum(map(len, rows)), width=max(map(len, rows), default=0),
                                count=len(raw)))
    return dict(profiles=len(records), complete_censuses=len(records), checks=records)


def main():
    here = Path(__file__).resolve().parent
    dependencies = ('DeletionLogic', 'DeletionClauseLogic', 'DeletionBlockerOptimum')
    inputs = [Path(__file__).resolve(), here / 'verify_tight_cnf.py', here / 'check_tight_cover.py']
    inputs.extend(ROOT / name for name in (
        'encodings/deletion_cnf.py', 'graphs.py', 'families/deletions.py',
    ))
    verify(dependencies, ('DeletionObstructionOptimum',), inputs, replay, 'graph-deletion-obstruction-optimum-lean.json')


if __name__ == '__main__':
    main()
