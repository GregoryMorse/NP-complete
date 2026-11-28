"""Replay the odd-cycle transversal parity circuit against production and a BFS oracle."""

from itertools import combinations
import json
from pathlib import Path

from np.circuits import CircuitCNF
from np.encodings.cardinality import choose
from np.encodings.deletion_cnf import bipartite
from np.encodings.logic import Logic
from np.families.deletion_views import cover_view
from np.families.deletions import GraphDeletion
from np.graphs import Graph
from np.transforms.deletions import deletion_to_cnf

from .check_tight_cover import target_census
from .lean_replay import ROOT, verify
from .verify_directed_reach_cnf import MODES
from .verify_tight_cnf import code, sat_words


FIXTURE = r'''
import DeletionParityShape
import Lean.Data.Json
open NPFormal NPFormal.TightCoverBudget NPFormal.DeletionParityReach
open NPFormal.DeletionReachBudget (Mode)

def signed {n : Nat} (l : Literal n) : Int :=
  if l.positive then Int.ofNat (l.index.val+1) else -Int.ofNat (l.index.val+1)

def pack {n : Nat} (w : Fin n → Bool) : Nat :=
  ((List.finRange n).map (fun i => if w i then 2^i.val else 0)).sum

def report {n : Nat} (es : Edges n) (k : Nat) (mode : Mode) (narrow : Bool) : List (List (List Int)) :=
  let s := state es k mode narrow
  let e := witnesses es k mode narrow
  let f := output es k mode narrow
  let prior := (DeletionReachBudget.prepare n k mode narrow).state
  let d := DeletionParityShape.unitCount prior es
  let rows := (List.range (2^n)).filterMap fun u =>
    let w := fun i : Fin n => u.testBit i.val
    if h : MemoizedPrograms.valid s.script w=true then
      let base := Eq.mp (congrArg (·=true) (MemoizedPrograms.valid_correct s.script w)) h
      let found := e.encode ⟨w,(valid es k mode narrow w).mp base⟩
      some [u,pack found.val,pack (e.decode found).val]
    else none
  [[[Int.ofNat f.n,Int.ofNat (TightCoverCNF.width f)]] ++ f.clauses.map (List.map signed),
    [(Int.ofNat prior.N)::(GuardedPrograms.output prior.script).clauses.map (fun row => Int.ofNat row.length)],
    rows.map (List.map Int.ofNat),[[Int.ofNat d]]]
'''


def fixture_cases():
    for n in range(5):
        edges = tuple(combinations(range(n), 2))
        for mask in range(1 << len(edges)):
            graph = Graph(n, tuple(e for i, e in enumerate(edges) if mask & (1 << i)), directed=False)
            k = mask % (n+1)
            yield f'small_{n}_{mask}', graph, k, tuple(MODES)[mask % len(MODES)], bool(mask % 2)
    for n in (3, 4, 5):
        ring = Graph(n, tuple((i, (i+1) % n) for i in range(n)), directed=False)
        for mode in MODES:
            for narrow in (False, True):
                yield f'ring_{n}', ring, n-2, mode, narrow
    triangles = ((0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5))
    for bound in (0, 1, 2, 6, 7):
        yield 'disjoint_triangles', Graph(6, triangles, directed=False), bound, 'unary', True
    for narrow in (False, True):
        yield 'joined_triangles', Graph(6, triangles + ((2, 3),), directed=False), 2, 'binary', narrow


def setup(p, mode, narrow):
    circuit = CircuitCNF(p.slots, constant=True, width_three=narrow)
    logic = Logic(circuit)
    if p.threshold < p.slots:
        MODES[mode](logic, tuple(range(1, p.slots+1)), p.threshold)
    previous = circuit.finish()
    bipartite(logic, p, lambda i: i+1)
    return previous, circuit


def compare(name, graph, bound, mode, narrow, observed):
    p = GraphDeletion(graph, bound, 'odd-cycle-transversal')
    tape, (previous,), words, ((units,),) = observed
    prior, circuit = setup(p, mode, narrow)
    target = circuit.finish()
    assert tape == [[target.nvars, target.parameters['k']], *map(list, target.clauses)], (name, mode, narrow)
    assert previous == [prior.nvars, *map(len, prior.clauses)]
    gates = target.nvars-prior.nvars
    fresh = target.clauses[len(prior.clauses):]
    d = sum(len(row) == 1 for row in fresh)
    ports = 2*graph.nvertices
    assert d == units <= graph.nvertices
    assert 0 <= gates <= len(graph.edges)+ports*ports*(ports-1)
    assert len(fresh) == 3*gates+d and sum(map(len, fresh)) == 7*gates+d
    assert not narrow or target.is_3cnf
    raw = target_census(p, independent=True)
    good = {}
    for u in range(1 << p.slots):
        w = tuple(bool(u & (1 << i)) for i in range(p.slots))
        image = circuit.evaluate(w)
        assert target.accepts(image) == (w in raw), (name, u)
        if w in raw:
            good[u] = code(image)
    assert len(words) == len(good) and {u: v for u, v, _ in words} == good
    assert all(u == back for u, _, back in words)
    complete = target.nvars <= 12
    if complete:
        assert sat_words(target.nvars, target.clauses) == set(good.values())
    registered = (
        bound > 0
        and (False,)*p.slots not in raw
        and cover_view(p) is None
        and (bound >= p.slots or choose(p.slots, bound, narrow, mode) == mode)
    )
    if registered:
        compiled = deletion_to_cnf(p, width_three=narrow, cardinality_encoding=mode, graph_encoding='reachability')
        assert compiled.target == target and compiled.counting == 'bijective'
        assert {code(w): code(compiled.encode(w)) for w in raw} == good
        assert all(compiled.decode(compiled.encode(w)) == w for w in raw)
    return dict(fixture=name, n=graph.nvertices, edges=len(graph.edges), bound=bound, mode=mode, narrow=narrow,
                parameters=[target.parameters[q] for q in ('n', 'm', 'L', 'k')], gates=gates, diagonal=d,
                count=len(words), complete_target=complete, registered=registered)


def lean_call(graph, bound, mode, narrow):
    edges = ','.join(f'({a},{b})' for a, b in graph.edges)
    return f'report (n:={graph.nvertices}) [{edges}] {bound} .{mode} {str(narrow).lower()}'


def replay(lean, work):
    cases = tuple(fixture_cases())
    probe = work / 'ParityReachFixture.lean'
    small = tuple(case for case in cases if case[1].nvertices < 6)
    batches = [small[start:start+12] for start in range(0, len(small), 12)]
    batches.extend((case,) for case in cases if case[1].nvertices >= 6)
    checks = []
    for batch in batches:
        probe.write_text(FIXTURE + '\ndef main : IO Unit := do\n' +
                         ''.join(f'  IO.println (Lean.toJson ({lean_call(*case[1:])})).compress\n'
                                 for case in batch), encoding='utf-8')
        reports = map(json.loads, lean('--run', probe.name).splitlines())
        checks.extend(compare(*case, report) for case, report in zip(batch, reports, strict=True))
    return dict(profiles=len(checks), registered_profiles=sum(x['registered'] for x in checks),
                round_trips=sum(x['count'] for x in checks), complete_raw_censuses=len(checks),
                complete_target_censuses=sum(x['complete_target'] for x in checks), checks=checks)


def main():
    here = Path(__file__).resolve().parent
    dependencies = ('TightCoverBudget', 'DeletionFan', 'DeletionCliqueBudget', 'TightCoverCNF', 'DeletionDirectBudget',
                    'DeletionLogic', 'DeletionUnaryBudget', 'DeletionBudgetAttach', 'DeletionBinaryAdder',
                    'DeletionBinaryTree', 'DeletionClauseLogic', 'DeletionBinaryBudget', 'DeletionBidirectedView',
                    'DeletionWarshall', 'DeletionWarshallCircuit', 'DeletionDirectedInit', 'DeletionInlinePrefix',
                    'DeletionReachBudget', 'DeletionDirectedReach', 'DeletionGateGrowth', 'DeletionDirectedShape')
    selected = ('DeletionParityWalk', 'DeletionSymmetricClosure', 'DeletionParityGraph', 'DeletionParityReach',
                'DeletionParityShape')
    inputs = [Path(__file__).resolve(), here / 'verify_tight_cnf.py', here / 'check_tight_cover.py',
              here / 'verify_directed_reach_cnf.py']
    inputs.extend(ROOT / name for name in (
        'model.py', 'circuits.py', 'encodings/cardinality.py', 'encodings/logic.py', 'encodings/binary_domains.py',
        'encodings/deletion_cnf.py', 'transforms/deletions.py', 'graphs.py', 'families/deletion_views.py',
        'families/deletions.py', 'families/independent_sets.py',
    ))
    verify(dependencies, selected, inputs, replay, 'graph-deletion-parity-reach-lean.json')


if __name__ == '__main__':
    main()
