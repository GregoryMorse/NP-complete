"""Replay the zero-variable graph-deletion outputs through both typed targets."""

import json
from itertools import product
from pathlib import Path

from np.encodings.cardinality import ENCODINGS
from np.encodings.deletion_cnf import GRAPH_ENCODINGS
from np.families.deletion_views import checked_clique_partition, cover_view
from np.families.deletions import GraphDeletion, KINDS
from np.graphs import Graph
from np.transforms.deletions import deletion_to_cnf

from .check_tight_cover import target_census
from .cover_probe import PORT_LAYOUT, edge_tape, port_arguments
from .lean_replay import ROOT, verify
from .verify_graph_views import raw_ports


FIXTURE = r'''
import DeletionConstantCNF
import Lean.Data.Json
open NPFormal NPFormal.DeletionConstantCNF
open TightCoverBudget DeletionCliqueBudget
''' + PORT_LAYOUT + r'''

def describe {W : Type} (out : DeletionCoverDispatch.Encoding W) (sample : Option W)
    (word : W → List Bool) : List (List Nat) :=
  let flat := out.flat
  let narrow := out.narrow.val
  let sizes := fun (f : CNF) =>
    [f.n, f.clauses.length, (f.clauses.map List.length).sum, TightCoverCNF.width f]
  let check := fun {f : CNF} (codec : WitnessEquiv W (Solutions satProblem f)) =>
    sample.toList.map fun w =>
      let target := codec.encode w
      let raw := codec.decode target
      f.n :: ((word raw).map Bool.toNat)
  [sizes flat,sizes narrow] ++ check out.flatWitnesses ++ check out.narrowWitnesses

def readWord {n : Nat} {test : (Fin n → Bool) → Prop} {k : Int}
    (w : SignedWords test k) : List Bool :=
  (List.finRange n).map w.val

def negCase (n : Nat) (k : Int) : Option (List (List Nat)) :=
  if h : k<0 then
    some (describe (negative (fun _ : Fin n → Bool => True) k h) none readWord)
  else none

def emptyCase (k : Int) : Option (List (List Nat)) :=
  if h : 0≤k then
    some (describe (emptySlots (fun _ => True) k h trivial)
      (some ⟨blank,trivial,by simpa [blank_count] using h⟩) readWord)
  else none

def zeroCase (n : Nat) (live : Bool) : Option (List (List Nat)) :=
  let fixture := zero (fun _ : Fin n → Bool => live=true) live Iff.rfl
  if h : live=true then
    some (describe fixture (some ⟨blank,h,by simp [blank_count]⟩) readWord)
  else some (describe fixture none readWord)

def oneBlock {n : Nat} (_ : Fin n) : Fin 1 := 0

def checkClique {n : Nat} (edges : Edges n) : Bool :=
  (List.finRange n).all fun u => (List.finRange n).all fun v =>
    decide (u≠v → oneBlock u=oneBlock v → adjacent edges u v)

theorem checkedClique {n : Nat} (edges : Edges n) (ok : checkClique edges=true) :
    cliques edges oneBlock := by
  intro u v distinct same
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp ok u (List.mem_finRange u)) v (List.mem_finRange v)) distinct same

def rejected {W : Type} (out : DeletionCoverDispatch.Encoding W) : Option (List (List Nat)) :=
  some (describe out none (fun _ => []))

def fanFloor {m : Nat} (raw : Edges m) (k : Nat) (mode : DeletionFan.Mode) :
    Option (List (List Nat)) :=
  if low : k<(DeletionFanParser.coreLabels raw).length-1 then
    if cv : checkClique (DeletionFanParser.base raw)=true then
      if checked : DeletionFanParser.checked raw k (some oneBlock)=true then
        rejected (parsedFan raw k oneBlock (checkedClique _ cv) low checked mode)
      else none
    else none
  else none

def portFloor {m n : Nat} (raw : Edges (m+1)) (base : Edges n) (names : Edges (m+1)) (k : Nat) :
    Option (List (List Nat)) :=
  withPortLayout raw base names fun p layout vertex arc =>
    if low : k<n-1 then
      if cv : checkClique p.edges=true then
        if checked : DeletionProductionViews.portCheck layout raw vertex arc k (some oneBlock)=true then
          rejected (certifiedPorts layout raw vertex arc k oneBlock (checkedClique _ cv) low checked)
        else none
      else none
    else none

def reciprocalFloor {m : Nat} (raw : Edges m) (k : Nat) : Option (List (List Nat)) :=
  if low : k<m-1 then
    if cv : checkClique (DeletionBidirectedView.base raw)=true then
      if checked : DeletionBidirectedView.checked raw=true then
        rejected (reciprocal raw checked oneBlock (checkedClique _ cv) k low)
      else none
    else none
  else none
'''


def cases():
    for kind in KINDS:
        directed = kind.startswith('directed')
        cycle = (((0, 1), (1, 0)) if directed else ((0, 1), (0, 2), (1, 2)))
        live = Graph(3, ((0, 1),), directed)
        dead = Graph(3, cycle, directed)
        yield 'negative', GraphDeletion(live, -1, kind)
        yield 'minimum_signed_128', GraphDeletion(dead, -(1 << 127), kind)
        yield 'empty', GraphDeletion(Graph(0, (), directed), 0, kind)
        yield 'zero_feasible', GraphDeletion(live, 0, kind)
        yield 'zero_infeasible', GraphDeletion(dead, 0, kind)
    yield 'arc_empty_slots', GraphDeletion(Graph(6, (), True), 17, 'directed-feedback-arc-set')
    triangle = ((0, 1), (0, 2), (1, 2))
    both_directions = tuple(arc for a, b in triangle for arc in ((a, b), (b, a)))
    attachments = tuple(edge for i, (a, b) in enumerate(triangle, 3) for edge in ((a, i), (b, i)))
    fan = Graph(6, (*triangle, *attachments), False)
    yield 'below_clique_floor', GraphDeletion(fan, 1, 'feedback-vertex-set')
    yield 'below_clique_floor', GraphDeletion(fan, 1, 'odd-cycle-transversal')
    yield 'below_clique_floor', GraphDeletion(Graph(3, both_directions, True), 1, 'directed-feedback-vertex-set')
    bundles = {arc: (True, 0) for arc in both_directions}
    yield 'below_clique_floor', GraphDeletion(raw_ports(3, triangle, bundles), 1, 'directed-feedback-arc-set')


def lean_case(name, source, census):
    n, k = source.slots, source.threshold
    if name == 'below_clique_floor':
        assert not census
        view = cover_view(source)
        assert view is not None
        checked = checked_clique_partition(view.conflicts)
        assert checked is not None and len(checked[0]) == 1
        assert k < len(view.original) - len(checked[0])
        if source.kind == 'directed-feedback-arc-set':
            return f'portFloor {port_arguments(source, view)} {k}'
        args = f'(m:={source.graph.nvertices}) {edge_tape(source.graph.edges)} {k}'
        if source.kind == 'directed-feedback-vertex-set':
            return f'reciprocalFloor {args}'
        mode = 'forest' if source.kind == 'feedback-vertex-set' else 'oddCycle'
        return f'fanFloor {args} .{mode}'
    if k < 0:
        return f'negCase {n} ({k})'
    if n == 0:
        return f'emptyCase {k}'
    assert k == 0
    return f'zeroCase {n} {"true" if census else "false"}'


def check_recipes(source, census):
    expected_clauses = () if census else ((),)
    expected_formula = (0, len(expected_clauses), 0, 0)
    for width_three, cardinality, graph in product((False, True), ENCODINGS, GRAPH_ENCODINGS):
        red = deletion_to_cnf(source, width_three=width_three, graph_encoding=graph,
                               cardinality_encoding=cardinality)
        target = red.target
        assert red.counting == 'bijective'
        assert target.clauses == expected_clauses
        assert tuple(target.parameters[k] for k in ('n', 'm', 'L', 'k')) == expected_formula
        assert target.accepts(()) == bool(census)
        for w in census:
            assert tuple(red.encode(w)) == () and red.decode(()) == w
    return 2*len(ENCODINGS)*len(GRAPH_ENCODINGS)


def replay(lean, work):
    reports = []
    programs = []
    for name, source in cases():
        census = target_census(source, independent=True)
        assert not census or census == {(False,) * source.slots}, (name, source.kind)
        if source.threshold < 0:
            assert not census
        recipes = check_recipes(source, census)
        programs.append(lean_case(name, source, census))
        reports.append(dict(case=name, kind=source.kind, budget=source.threshold, slots=source.slots,
                            count=len(census), parameters=[0, int(not census), 0, 0],
                            recipe_requests=recipes))
    probe = work / 'ConstantFixtures.lean'
    probe.write_text(FIXTURE + '\ndef main : IO Unit := do\n' +
                     '  IO.println (Lean.toJson ([' + ',\n    '.join(programs) + '])).compress\n',
                     encoding='utf-8')
    result = json.loads(lean('--run', probe.name))
    for seen, case in zip(result, reports, strict=True):
        size = case['parameters']
        witness = [[0] * (1+case['slots'])] * (2*case['count'])
        assert seen == [size, size, *witness], (seen, case)
    return dict(raw_profiles=len(reports), typed_targets=2*len(reports),
                total_recipe_requests=sum(r['recipe_requests'] for r in reports), checks=reports)


def main():
    here = Path(__file__).resolve().parent
    inputs = [Path(__file__).resolve(), *(here / name for name in (
        'check_tight_cover.py', 'cover_probe.py', 'verify_graph_views.py',
    ))]
    inputs.extend(ROOT / name for name in (
        'circuits.py', 'model.py', 'graphs.py', 'encodings/cardinality.py', 'encodings/deletion_cnf.py',
        'families/deletions.py', 'families/deletion_views.py', 'transforms/deletions.py',
    ))
    verify((), ('DeletionConstantCNF',), inputs, replay, 'graph-deletion-constant-cnf-lean.json')


if __name__ == '__main__':
    main()
