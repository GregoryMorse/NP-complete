"""Replay the signed exact route frontier at all three numeric endpoints."""

import json
from contextlib import nullcontext
from itertools import product
from pathlib import Path
from unittest.mock import patch

from np.families.deletions import GraphDeletion
from np.graphs import Graph
from np.reductions import count_factor
from np.routing import build_path
from np.transforms.deletions import deletion_to_cnf

from .lean_replay import ROOT, verify
from .verify_fallback_cnf import code, source_words
from .verify_fallback_routes import OBJECTIVES, endpoint_instance, model_count, stage
from .verify_signed_dispatch import SIGNED_FIXTURE, audit_sources


FIXTURE = 'import DeletionSignedRoutes\n' + SIGNED_FIXTURE + r'''
open NumericILP (sumProblem knapsackProblem)
open DeletionSignedRoutes (Request menu best)

def requestBudgetName : BudgetRequest → String
  | .auto => "auto"
  | .binary => "binary"
  | .unary => "unary"
  | .direct => "direct"

def requestGraphName : GraphRequest → String
  | .auto => "auto"
  | .cycles => "cycles"
  | .reachability => "reachability"

def routeLabel (r : Request) : Lean.Json :=
  Lean.Json.arr #[Lean.toJson (requestBudgetName r.budget),Lean.toJson (requestGraphName r.graph),
    Lean.toJson r.narrow,Lean.toJson r.useCover]

def numbers {n : Nat} (x : Fin n → Nat) : Lean.Json :=
  Lean.toJson ((List.finRange n).map x)

def routeData {W : Type} {P : Problem} (metrics : List (P.Instance → Nat))
    (fields : P.Instance → List Lean.Json) (mask : (p : P.Instance) → Solutions P p → Nat)
    (raw : List (Nat × W)) (bits : W → Nat) (plans : List (Request × Candidate W P)) : Lean.Json :=
  let records := plans.map fun (r,c) =>
    let words : List (List Nat) := raw.map fun (i,w) =>
      let output := c.witnesses.encode w
      [i,mask c.output output,bits (c.witnesses.decode output)]
    let size := metrics.map (fun (metric : P.Instance → Nat) => metric c.output)
    Lean.Json.mkObj [("recipe",routeLabel r),("size",Lean.toJson size),
      ("instance",Lean.toJson (fields c.output)),("words",Lean.toJson words)]
  Lean.Json.mkObj [("recipes",Lean.toJson records),
    ("frontier",Lean.toJson ((best metrics plans).map (fun r => routeLabel r.1)))]

def numericReciprocal (es : Edges 2) (k : Int) (destination : Nat)
    (clean : es.all (fun e => decide (e.1≠e.2))=true) (simple : es.Nodup) : Lean.Json :=
  let kind := Kind.directedVertex
  let shape := cleanGraph .directedVertex es clean simple (fun h => by cases h)
  let view := fun _ : Unit =>
    reciprocal es shape k.toNat (checkedPartition (DeletionBidirectedView.base es) (fun _ => (0 : Fin 1)))
  let check := reachState kind es 2 .direct false
  let raw : List (Nat × SignedSource kind es k) := (List.range 4).filterMap fun u =>
    let w := fun i : Fin 2 => u.testBit i.val
    if fits : (TightCoverBudget.selectedCount w : Int) ≤ k then
      if live : MemoizedPrograms.valid check.script w=true then
        let valid := Eq.mp (congrArg (·=true) (MemoizedPrograms.valid_correct check.script w)) live
        let good := ((reach_valid kind es shape 2 .direct false w).mp valid).2
        some (u,⟨w,good,fits⟩)
      else none
    else none
  let bits := fun w : SignedSource kind es k => pack w.val
  match destination with
  | 0 => routeData (P:=sumProblem) [fun p => p.n,fun p => p.itemBits,fun p => p.targetBits,SumFields.payload]
      (fun p => [numbers p.items,Lean.toJson p.target]) (fun _ w => pack w.val) raw bits
      (menu kind es shape k view DeletionSignedRoutes.subsetSum)
  | 1 => routeData (P:=knapsackProblem)
      [fun p => p.n,fun p => p.weightBits,fun p => p.profitBits,fun p => p.capacityBits,fun p => p.goalBits,
        fun p => p.n * (p.weightBits+p.profitBits) + p.capacityBits + p.goalBits]
      (fun p => [numbers p.weights,numbers p.profits,Lean.toJson p.capacity,Lean.toJson p.goal])
      (fun _ w => pack w.val) raw bits (menu kind es shape k view DeletionSignedRoutes.knapsack)
  | _ => routeData (P:=PartitionSum.problem) [fun p => p.n,fun p => p.itemBits,PartitionForward.payload]
      (fun p => [numbers p.items]) (fun _ w => pack w.val) raw bits
      (menu kind es shape k view DeletionSignedRoutes.partition)
'''


def expected(source, destination):
    domain = ('auto', 'binary', 'unary', 'direct'), ('auto', 'cycles', 'reachability'), (False, True), (False, True)
    records, complete = [], 0
    raw_words = sorted(source_words(source), key=code)
    for budget, graph, narrow, cover in product(*domain):
        guard = nullcontext() if cover else patch('np.encodings.deletion_cnf.cover_view', return_value=None)
        with guard:
            prefix = deletion_to_cnf(source, width_three=narrow, cardinality_encoding=budget, graph_encoding=graph)
        start = '3sat' if narrow else 'sat'
        suffix_ids = [stage(start, 'subset-sum', 'sat_to_subset_sum')]
        if destination != 'subset-sum':
            suffix_ids.append(stage('subset-sum', destination, f'sum_to_{destination}'))
        suffix = build_path(start, suffix_ids, prefix.target)
        assert count_factor(prefix) == count_factor(suffix) == 1
        target = suffix.target
        words = []
        for word in raw_words:
            image = suffix.encode(prefix.encode(word))
            decoded = prefix.decode(suffix.decode(image))
            assert target.accepts(image) and decoded == word
            words.append([code(word), code(image), code(decoded)])
        assert len({image for _, image, _ in words}) == len(words)
        if target.parameters['n'] <= 26:
            assert model_count(target) == len(words)
            complete += 1
        records.append(dict(recipe=[budget, graph, narrow, cover], words=words,
                            instance=endpoint_instance(destination, target),
                            size=[target.parameters[k] for k in OBJECTIVES[destination]]))
    frontier = [r['recipe'] for r in records if not any(
        q['size'] != r['size'] and all(a <= b for a, b in zip(q['size'], r['size'], strict=True)) for q in records)]
    return dict(recipes=records, frontier=frontier), complete


def replay(lean, work):
    checks = []
    path = work / 'SignedRouteFixture.lean'
    graph = Graph(2, ((0, 1), (1, 0)), True)
    for bound, (index, destination) in product((-1, 1), enumerate(OBJECTIVES)):
        print(f'Signed routes to {destination}, bound {bound}', flush=True)
        source = GraphDeletion(graph, bound, 'directed-feedback-vertex-set')
        want, complete = expected(source, destination)
        call = f'numericReciprocal [(0,1),(1,0)] ({bound}) {index} (by decide) (by decide)'
        path.write_text(FIXTURE + f'\ndef main : IO Unit := IO.println ({call}).compress\n', encoding='utf-8')
        output = lean('--run', path.name, timeout=180)
        try:
            got = json.loads(output)
        except json.JSONDecodeError as error:
            raise RuntimeError(f'{path.name} did not emit JSON:\n{output[:3000]}') from error
        if got != want:
            for recipe, reference in zip(got['recipes'], want['recipes'], strict=True):
                assert recipe == reference, (bound, destination, recipe['recipe'],
                                             [k for k in recipe if recipe[k] != reference[k]])
            assert got['frontier'] == want['frontier'], (bound, destination, got['frontier'], want['frontier'])
        assert got == want, (bound, destination)
        checks.append(dict(bound=bound, destination=destination, requests=len(got['recipes']),
                           complete_target_inventories=complete, frontier_requests=len(got['frontier']),
                           encode_decode=sum(len(r['words']) for r in got['recipes'])))
    return dict(requests=sum(c['requests'] for c in checks), profiles=checks,
                complete_target_inventories=sum(c['complete_target_inventories'] for c in checks),
                encode_decode=sum(c['encode_decode'] for c in checks))


def main():
    here = Path(__file__).resolve().parent
    inputs = audit_sources()
    inputs.extend(here / name for name in ('verify_signed_routes.py', 'verify_fallback_routes.py'))
    inputs.extend(ROOT / name for name in (
        'reductions.py', 'registry.py', 'routing.py', 'formulas.py',
        'reductions.json', 'routes.json', 'reduction_formulas.json', 'classic_sizes.py',
        'transforms/numeric.py', 'families/numeric.py', 'encodings/partition_forward.py',
    ))
    verify(('DeletionSignedForestInput',), ('DeletionSignedRoutes',), inputs, replay,
           'graph-deletion-signed-routes-lean.json')


if __name__ == '__main__':
    main()
