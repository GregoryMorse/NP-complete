"""Replay the directed reachability branch against production and a DAG oracle."""

import json
from pathlib import Path

from np.circuits import CircuitCNF
from np.encodings.cardinality import binary, choose, direct, unary
from np.encodings.deletion_cnf import directed
from np.encodings.logic import Logic
from np.families.deletion_views import cover_view
from np.families.deletions import GraphDeletion
from np.graphs import Graph
from np.transforms.deletions import deletion_to_cnf

from .check_tight_cover import acyclic_by_reachability, target_census
from .lean_replay import ROOT, verify
from .verify_tight_cnf import code, sat_words


FIXTURE = r'''
import DeletionDirectedShape
import Lean.Data.Json
open NPFormal NPFormal.TightCoverBudget
open NPFormal.DeletionReachBudget (Mode)
open NPFormal.DeletionDirectedReach

def signed {n : Nat} (l : Literal n) : Int :=
  if l.positive then Int.ofNat (l.index.val+1) else -Int.ofNat (l.index.val+1)

def tape (f : CNF) : List (List Int) :=
  [[Int.ofNat f.n,Int.ofNat (TightCoverCNF.width f)]] ++ f.clauses.map (List.map signed)

def pack {n : Nat} (w : Fin n → Bool) : Nat :=
  ((List.finRange n).map (fun i => if w i then 2^i.val else 0)).sum

def records {m : Nat} (s : DeletionLogic.State m) (valid : (Fin m → Bool) → Prop)
    (law : ∀ w,s.valid w=true ↔ valid w)
    (e : WitnessEquiv {w // valid w} (Solutions satProblem (GuardedPrograms.output s.script)))
    (codes : List Nat) : List (List Nat) :=
  codes.filterMap fun u =>
    let w := fun i : Fin m => u.testBit i.val
    if h : MemoizedPrograms.valid s.script w=true then
      let base := Eq.mp (congrArg (·=true) (MemoizedPrograms.valid_correct s.script w)) h
      let found := e.encode ⟨w,(law w).mp base⟩
      some [u,pack found.val,pack (e.decode found).val]
    else none

def report {n : Nat} (arcs : Edges n) (arcMode : Bool) (k : Nat) (mode : Mode)
    (narrow : Bool) (small : Bool) : List (List (List Int)) :=
  if simple : arcs.Nodup then
    if arcMode then
      let state := arcState arcs k mode narrow
      let prior := (DeletionReachBudget.prepare arcs.length k mode narrow).state
      let e := arcWitnesses arcs k mode narrow simple
      let rows := if small then records state _ (arc_valid arcs k mode narrow simple) e (List.range (2^arcs.length))
        else []
      let d := DeletionDirectedShape.unitCount prior (DeletionDirectedInit.arcJobs arcs)
      [tape (arcOutput arcs k mode narrow),[(Int.ofNat prior.N)::(GuardedPrograms.output prior.script).clauses.map
        (fun row => Int.ofNat row.length)],rows.map (List.map Int.ofNat),[[Int.ofNat d]]]
    else
      let state := vertexState arcs k mode narrow
      let prior := (DeletionReachBudget.prepare n k mode narrow).state
      let e := vertexWitnesses arcs k mode narrow simple
      let rows := if small then records state _ (vertex_valid arcs k mode narrow simple) e (List.range (2^n))
        else []
      let d := DeletionDirectedShape.unitCount prior (DeletionDirectedInit.vertexJobs arcs)
      [tape (vertexOutput arcs k mode narrow),[(Int.ofNat prior.N)::(GuardedPrograms.output prior.script).clauses.map
        (fun row => Int.ofNat row.length)],rows.map (List.map Int.ofNat),[[Int.ofNat d]]]
  else []
'''


MODES = {'direct': direct, 'unary': unary, 'binary': binary}
KINDS = ('directed-feedback-vertex-set', 'directed-feedback-arc-set')


def fixture_cases():
    for n in range(4):
        edges = tuple((u, v) for u in range(n) for v in range(n) if u != v)
        for mask in range(1 << len(edges)):
            graph = Graph(n, tuple(e for i, e in enumerate(edges) if mask & (1 << i)), True)
            for kind in KINDS:
                slots = len(graph.edges) if kind == KINDS[1] else n
                p = GraphDeletion(graph, 1, kind)
                mode = tuple(MODES)[mask % len(MODES)]
                yield f'small_{n}_{mask}', p, mode, bool((mask + (kind == KINDS[1])) % 2), True
                if not slots:
                    yield 'zero_slots', GraphDeletion(graph, 0, kind), 'direct', False, True
    for n in (3, 4, 5):
        for kind in KINDS:
            ring = Graph(n, tuple((i, (i+1) % n) for i in range(n)), True)
            for mode in MODES:
                for narrow in (False, True):
                    yield f'ring_{n}', GraphDeletion(ring, n-2, kind), mode, narrow, True
    dense = tuple((u, v) for u in range(5) for v in range(5) if u != v)[:-3]
    for narrow in (False, True):
        yield 'wide_comparison', GraphDeletion(Graph(5, dense, True), 14, KINDS[1]), 'binary', narrow, False
    parts = ((0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (2, 3))
    for kind in KINDS:
        for narrow in (False, True):
            yield 'joined_cycles', GraphDeletion(Graph(6, parts, True), 2, kind), 'unary', narrow, True


def setup(instance, mode, narrow):
    c = CircuitCNF(instance.slots, constant=True, width_three=narrow)
    logic = Logic(c)
    if instance.threshold < instance.slots:
        MODES[mode](logic, tuple(range(1, instance.slots+1)), instance.threshold)
    prior = c.finish()
    directed(logic, instance, lambda i: i+1)
    return prior, c


def raw_accepts(p, w):
    if sum(w) > p.threshold:
        return False
    if p.arcs:
        edges = tuple(e for i, e in enumerate(p.graph.edges) if not w[i])
    else:
        edges = tuple((a, b) for a, b in p.graph.edges if not (w[a] or w[b]))
    return acyclic_by_reachability(Graph(p.graph.nvertices, edges, True))


def compare(name, p, mode, narrow, small, observed):
    tape, (previous,), words, ((units,),) = observed
    prior, circuit = setup(p, mode, narrow)
    target = circuit.finish()
    assert tape == [[target.nvars, target.parameters['k']], *map(list, target.clauses)], (name, p.kind, mode, narrow)
    assert previous == [prior.nvars, *map(len, prior.clauses)]
    g = target.nvars-prior.nvars
    rows = target.clauses[len(prior.clauses):]
    d = sum(len(row) == 1 for row in rows)
    assert d == units <= p.graph.nvertices
    assert 0 <= g <= 2*p.graph.nvertices**3 + (0 if p.arcs else len(p.graph.edges))
    assert len(rows) == 3*g+d and sum(map(len, rows)) == 7*g+d
    if narrow:
        assert target.is_3cnf
    if small:
        raw = target_census(p, independent=True)
        probes = range(1 << p.slots)
    else:
        raw = None
        probes = {0, (1 << p.slots)-1, (1 << p.threshold)-1, (1 << (p.threshold+1))-1}
    good = {}
    for u in probes:
        w = tuple(bool(u & (1 << i)) for i in range(p.slots))
        accepted = w in raw if small else raw_accepts(p, w)
        image = circuit.evaluate(w)
        assert target.accepts(image) == accepted, (name, p.kind, mode, narrow, u)
        if accepted:
            good[u] = code(image)
    if small:
        assert len(words) == len(good)
        assert {u: v for u, v, _ in words} == good and all(u == back for u, _, back in words)
    else:
        assert not words
    complete = small and target.nvars <= 12
    if complete:
        assert sat_words(target.nvars, target.clauses) == set(good.values())
    registered = p.threshold > 0 and not p.accepts((False,) * p.slots) and cover_view(p) is None
    if registered and (p.threshold >= p.slots or choose(p.slots, p.threshold, narrow, mode) == mode):
        compiled = deletion_to_cnf(p, width_three=narrow, cardinality_encoding=mode, graph_encoding='reachability')
        assert compiled.target == target and compiled.counting == 'bijective'
        if small:
            assert {code(w): code(compiled.encode(w)) for w in raw} == good
            assert all(compiled.decode(compiled.encode(w)) == w for w in raw)
    else:
        registered = False
    return dict(fixture=name, kind=p.kind, n=p.graph.nvertices, arcs=len(p.graph.edges), slots=p.slots,
                bound=p.threshold, mode=mode, narrow=narrow, parameters=list(target.parameters[q]
                for q in ('n', 'm', 'L', 'k')), gates=g, diagonal=d, count=len(words) if small else None,
                complete_target=complete, registered=registered)


def lean_call(p, mode, narrow, small):
    arcs = ','.join(f'({a},{b})' for a, b in p.graph.edges)
    booleans = (str(flag).lower() for flag in (p.arcs, narrow, small))
    arc_mode, width, full = booleans
    return f'report (n:={p.graph.nvertices}) [{arcs}] {arc_mode} {p.threshold} .{mode} {width} {full}'


def replay(lean, work):
    cases = tuple(fixture_cases())
    probe = work / 'DirectedReachFixture.lean'
    checks = []
    for start in range(0, len(cases), 19):
        batch = cases[start:start+19]
        probe.write_text(FIXTURE + '\ndef main : IO Unit := do\n' +
                         ''.join(f'  IO.println (Lean.toJson ({lean_call(p, mode, narrow, small)})).compress\n'
                                 for _, p, mode, narrow, small in batch), encoding='utf-8')
        reports = map(json.loads, lean('--run', probe.name).splitlines())
        checks.extend(compare(*case, report) for case, report in zip(batch, reports, strict=True))
    return dict(profiles=len(checks), registered_profiles=sum(x['registered'] for x in checks),
                round_trips=sum(x['count'] or 0 for x in checks),
                complete_raw_censuses=sum(x['count'] is not None for x in checks),
                complete_target_censuses=sum(x['complete_target'] for x in checks), checks=checks)


def main():
    here = Path(__file__).resolve().parent
    selected = ('DeletionWarshall', 'DeletionWarshallCircuit', 'DeletionDirectedInit', 'DeletionInlinePrefix',
                'DeletionReachBudget', 'DeletionDirectedReach', 'DeletionGateGrowth', 'DeletionDirectedShape')
    dependencies = ('TightCoverBudget', 'DeletionCliqueBudget', 'TightCoverCNF', 'DeletionDirectBudget',
                    'DeletionLogic', 'DeletionUnaryBudget', 'DeletionBudgetAttach', 'DeletionBinaryAdder',
                    'DeletionBinaryTree', 'DeletionClauseLogic', 'DeletionBinaryBudget', 'DeletionBidirectedView')
    inputs = [Path(__file__).resolve(), here / 'verify_tight_cnf.py', here / 'check_tight_cover.py']
    inputs.extend(ROOT / name for name in (
        'model.py', 'circuits.py', 'encodings/cardinality.py', 'encodings/logic.py', 'encodings/binary_domains.py',
        'encodings/deletion_cnf.py', 'transforms/deletions.py', 'graphs.py', 'families/deletion_views.py',
        'families/deletions.py', 'families/independent_sets.py',
    ))
    verify(dependencies, selected, inputs, replay, 'graph-deletion-directed-reach-lean.json')


if __name__ == '__main__':
    main()
