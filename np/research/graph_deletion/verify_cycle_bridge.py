"""Audit witness transport between the cycle and reachability SAT encoders."""

import json
from pathlib import Path

from np.families.deletion_views import cover_view
from np.families.deletions import GraphDeletion, KINDS
from np.graphs import Graph
from np.transforms.deletions import deletion_to_cnf

from .check_tight_cover import target_census
from .lean_replay import ROOT, verify
from .verify_cycle_attach import cases as cycle_cases
from .verify_cycle_search import LEAN_KINDS
from .verify_tight_cnf import code


FIXTURE = r'''
import DeletionDirectedCycleBridge
import DeletionParityCycleBridge
import DeletionForestCycleBridge
import Lean.Data.Json
open NPFormal NPFormal.DeletionCycleSearch NPFormal.DeletionCycleGraph
open NPFormal.DeletionReachBudget (Mode)

def pack {n : Nat} (w : Fin n → Bool) : Nat :=
  ((List.finRange n).map (fun i => if w i then 2^i.val else 0)).sum

def records {s : Nat} (state : DeletionLogic.State s) (source : (Fin s → Bool) → Prop)
    (legal : ∀ w,state.valid w=true ↔ source w)
    (reach : WitnessEquiv {w // source w} (Solutions satProblem (GuardedPrograms.output state.script)))
    {out : CNF}
    (cycle : WitnessEquiv (Solutions satProblem (GuardedPrograms.output state.script)) (Solutions satProblem out)) :
    List (List Nat) :=
  (List.range (2^s)).filterMap fun u =>
    let w := fun i : Fin s => u.testBit i.val
    if good : MemoizedPrograms.valid state.script w=true then
      let sourceLaw := Eq.mp (congrArg (·=true) (MemoizedPrograms.valid_correct state.script w)) good
      let r := reach.encode ⟨w,(legal w).mp sourceLaw⟩
      let c := cycle.encode r
      let back := cycle.decode c
      some [u,pack r.val,pack c.val,pack back.val,pack (reach.decode back).val]
    else none

def report {n : Nat} (kind : Kind) (es : Edges n) (k : Nat) (mode : Mode) (narrow : Bool)
    (clean : es.all (fun e => decide (e.1≠e.2))=true) (simple : es.Nodup)
    (sorted : kind=.forest → es.all (fun e => decide (e.1<e.2))=true) : List (List Nat) :=
  let loopless := DeletionCycleIncidence.loop_test es clean
  match kind, sorted with
  | .directedVertex, _ =>
    match ready : DeletionCycleCNF.cycleRows .directedVertex es with
    | none => []
    | some _ =>
      records (DeletionDirectedReach.vertexState es k mode narrow) _
        (DeletionDirectedReach.vertex_valid es k mode narrow simple)
        (DeletionDirectedReach.vertexWitnesses es k mode narrow simple)
        (DeletionDirectedCycleBridge.vertexTransport es loopless simple k mode narrow ready)
  | .directedArc, _ =>
    match ready : DeletionCycleCNF.cycleRows .directedArc es with
    | none => []
    | some _ =>
      records (DeletionDirectedReach.arcState es k mode narrow) _
        (DeletionDirectedReach.arc_valid es k mode narrow simple)
        (DeletionDirectedReach.arcWitnesses es k mode narrow simple)
        (DeletionDirectedCycleBridge.arcTransport es loopless simple k mode narrow ready)
  | .odd, _ =>
    match ready : DeletionCycleCNF.cycleRows .odd es with
    | none => []
    | some _ =>
      records (DeletionParityReach.state es k mode narrow) _
        (DeletionParityReach.valid es k mode narrow)
        (DeletionParityReach.witnesses es k mode narrow)
        (DeletionParityCycleBridge.transport es loopless k mode narrow ready)
  | .forest, orderedAt =>
    let ordered : DeletionForestValidity.Ordered es :=
      ⟨simple,fun e found => of_decide_eq_true (List.all_eq_true.mp (orderedAt rfl) e found)⟩
    match ready : DeletionCycleCNF.cycleRows .forest es with
    | none => []
    | some _ =>
      records (DeletionForestReach.state es k mode narrow) _
        (DeletionForestReach.valid es k mode narrow ordered)
        (DeletionForestReach.witnesses es k mode narrow ordered)
        (DeletionForestCycleBridge.transport es loopless ordered k mode narrow ready)
'''


def cases():
    for p, mode, narrow in cycle_cases():
        if p.graph.nvertices == 3 or p.threshold in (p.slots-2, p.slots):
            yield p, mode, narrow
    two_cycle = Graph(4, ((0, 1), (1, 0), (1, 2), (2, 3)), True)
    chorded = Graph(5, ((0, 1), (0, 2), (1, 2), (2, 3), (3, 4), (1, 4)), False)
    for kind in KINDS:
        graph = two_cycle if kind.startswith('directed-') else chorded
        p = GraphDeletion(graph, 2, kind)
        assert cover_view(p) is None
        yield p, 'unary', True
    disjoint = Graph(5, ((0, 1), (1, 0), (2, 3), (3, 2), (3, 4)), True)
    for kind in KINDS[1:3]:
        p = GraphDeletion(disjoint, 1, kind)
        assert cover_view(p) is None
        yield p, 'direct', True


def command(p, mode, narrow):
    es = ','.join(f'({a},{b})' for a, b in p.graph.edges)
    return (f'report (n:={p.graph.nvertices}) .{LEAN_KINDS[p.kind]} '
            f'[{es}] {p.threshold} .{mode} {str(narrow).lower()} (by decide) (by decide) (by decide)')


def compare(p, mode, narrow, observed):
    reach = deletion_to_cnf(p, width_three=narrow, cardinality_encoding=mode, graph_encoding='reachability')
    cycle = deletion_to_cnf(p, width_three=narrow, cardinality_encoding=mode, graph_encoding='cycles')
    raw = target_census(p, independent=True)
    expected = set()
    for mask in raw:
        r = code(reach.encode(mask))
        c = code(cycle.encode(mask))
        u = code(mask)
        expected.add((u, r, c, r, u))
    assert set(map(tuple, observed)) == expected and len(observed) == len(expected), (p.kind, p.threshold)
    return dict(kind=p.kind, vertices=p.graph.nvertices, edges=len(p.graph.edges), bound=p.threshold,
                mode=mode, narrow=narrow, count=len(raw))


def replay(lean, work):
    fixtures = tuple(cases())
    probe = work / 'CycleBridgeFixture.lean'
    checks = []
    for start in range(0, len(fixtures), 8):
        batch = fixtures[start:start+8]
        calls = ''.join(f'  IO.println (Lean.toJson ({command(*case)})).compress\n' for case in batch)
        probe.write_text(FIXTURE + '\ndef main : IO Unit := do\n' + calls, encoding='utf-8')
        reports = map(json.loads, lean('--run', probe.name).splitlines())
        checks.extend(compare(*case, observed) for case, observed in zip(batch, reports, strict=True))
    return dict(profiles=len(checks), round_trips=sum(x['count'] for x in checks), checks=checks)


def main():
    here = Path(__file__).resolve().parent
    dependencies = ('TightCoverBudget', 'DeletionFan', 'DeletionCliqueBudget', 'TightCoverCNF',
                    'DeletionDirectBudget', 'DeletionLogic', 'DeletionUnaryBudget', 'DeletionBudgetAttach',
                    'DeletionBinaryAdder', 'DeletionBinaryTree', 'DeletionClauseLogic', 'DeletionBinaryBudget',
                    'DeletionBidirectedView', 'DeletionWarshall', 'DeletionWarshallCircuit', 'DeletionDirectedInit',
                    'DeletionInlinePrefix', 'DeletionReachBudget', 'DeletionDirectedReach', 'DeletionGateGrowth',
                    'DeletionDirectedShape', 'DeletionSymmetricClosure', 'DeletionParityWalk',
                    'DeletionParityGraph', 'DeletionParityReach', 'DeletionForestMerge', 'DeletionForestValidity',
                    'DeletionForestCircuit', 'DeletionForestReach', 'DeletionScriptWidth', 'DeletionBudgetWidth',
                    'DeletionBlockerOptimum', 'DeletionObstructionOptimum', 'DeletionBoundedSearch',
                    'DeletionCycleSearch', 'DeletionCycleGraph', 'DeletionCyclePrune', 'DeletionCycleCNF',
                    'DeletionCycleAttach')
    selected = ('DeletionWalkWords', 'DeletionSimpleCycle', 'DeletionCycleMasks', 'DeletionCycleIncidence',
                'DeletionDirectedCycleBridge', 'DeletionParityCycleBridge', 'DeletionForestCycleBridge')
    inputs = [Path(__file__).resolve(), here / 'verify_cycle_attach.py', here / 'verify_cycle_search.py',
              here / 'check_tight_cover.py', here / 'verify_tight_cnf.py']
    inputs.extend(ROOT / path for path in (
        'encodings/deletion_cnf.py', 'encodings/cardinality.py', 'encodings/logic.py', 'circuits.py',
        'encodings/binary_domains.py', 'transforms/deletions.py', 'graphs.py', 'model.py',
        'families/deletions.py', 'families/deletion_views.py',
    ))
    verify(dependencies, selected, inputs, replay, 'graph-deletion-cycle-bridge-lean.json')


if __name__ == '__main__':
    main()
