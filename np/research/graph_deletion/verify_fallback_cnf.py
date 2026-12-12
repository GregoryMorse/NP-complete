"""Replay the nonconstant graph-deletion dispatcher and both size selectors."""

import json
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb
from pathlib import Path
from subprocess import TimeoutExpired

from np.encodings.cardinality import ENCODINGS, binary, choose, direct, unary
from np.encodings.deletion_cnf import GRAPH_ENCODINGS, cycle_clauses, graph_choice
from np.encodings.functional import ArithmeticCircuit
from np.encodings.logic import Logic
from np.families.deletion_views import cover_view
from np.families.deletions import GraphDeletion, KINDS
from np.graphs import Graph
from np.solvers import models
from np.transforms.deletions import deletion_to_cnf

from .check_tight_cover import target_census
from .cover_probe import edge_tape
from .lean_replay import ROOT, verify
from .verify_cycle_search import LEAN_KINDS
from .verify_tight_cnf import code, sat_words


FIXTURE = r'''
import DeletionFallbackCNF
import Lean.Data.Json
open NPFormal NPFormal.DeletionFallbackCNF NPFormal.DeletionFallbackSelector
open DeletionCycleGraph (Edges)
open DeletionCycleSearch (Kind slots)
open DeletionReachBudget (Mode)

def budgetName : Mode → String
  | .direct => "direct"
  | .unary => "unary"
  | .binary => "binary"

def graphName : Option GraphRecipe → String
  | none => "budget"
  | some .cycles => "cycles"
  | some .reachability => "reachability"

def signed {n : Nat} (l : Literal n) : Int :=
  let id := Int.ofNat (l.index.val+1)
  if l.positive then id else -id

def pack {n : Nat} (word : Fin n → Bool) : Nat :=
  ((List.finRange n).map (fun i => if word i then 2^i.val else 0)).sum

def packTarget (narrow : Bool) (out : (target narrow).Instance) : Solutions (target narrow) out → Nat :=
  match narrow with
  | false => fun w => pack w.val
  | true => fun w => pack w.val

def readCNF (f : CNF) (bits : Nat) : Option (Solutions satProblem f) :=
  let w := fun i : Fin f.n => bits.testBit i.val
  if h : f.clauses.all (fun c => c.any (fun l => l.eval w)) = true then
    some ⟨w,(PalomarBridge.satisfied_iff_all f w).mpr h⟩
  else none

def readTarget (narrow : Bool) (out : (target narrow).Instance) (bits : Nat) :
    Option (Solutions (target narrow) out) :=
  match narrow with
  | false => readCNF out bits
  | true => readCNF out.val bits

inductive Probe where
  | masks (codes : List Nat)
  | images (pairs : List (Nat × Nat))

def codeReport (s k : Nat) (narrow : Bool) (request : BudgetRequest) : Lean.Json :=
  let mode := DeletionBudgetSelection.choose s k narrow request
  let count := if k<s then (DeletionBudgetSelection.binomialRow (k+1) s)[k+1] else 0
  let candidates : List Mode :=
    if k≥s then [] else if DeletionBudgetSelection.directAllowed s k then [.binary,.direct,.unary] else [.binary,.unary]
  let costs := candidates.map fun mode =>
    let c := budgetScore s k narrow mode
    (budgetName mode,[c.literals,c.variables,c.clauses,c.width])
  Lean.Json.mkObj [("mode",Lean.toJson (budgetName mode)),("rows",Lean.toJson count),("scores",Lean.toJson costs)]

def graphReport {n : Nat} (kind : Kind) (es : Edges n) (k : Nat)
    (request : BudgetRequest) (graph : GraphRequest) (narrow : Bool) (probe : Probe)
    (clean : es.all (fun e => decide (e.1≠e.2))=true) (simple : es.Nodup)
    (ordered : kind=.forest → es.all (fun e => decide (e.1<e.2))=true) : Lean.Json :=
  let shape : Clean kind es := ⟨DeletionCycleIncidence.loop_test es clean,simple,fun h =>
    ⟨simple,fun e mem => of_decide_eq_true (List.all_eq_true.mp (ordered h) e mem)⟩⟩
  let full := slots n es.length kind
  let check := reachState kind es full .direct false
  let good := MemoizedPrograms.valid check.script (fun _ => false)
  let selected := compile kind es shape k request graph narrow good (no_cut_iff kind es shape)
  let f := tape narrow selected.candidate.output
  let codec := selected.candidate.witnesses
  let words : List (List Nat) := match probe with
    | .masks codes => codes.filterMap fun (u : Nat) =>
      let w := fun i : Fin full => u.testBit i.val
      if fits : TightCoverBudget.selectedCount w≤k then
        if live : MemoizedPrograms.valid check.script w=true then
          let valid := Eq.mp (congrArg (·=true) (MemoizedPrograms.valid_correct check.script w)) live
          let good := ((reach_valid kind es shape full .direct false w).mp valid).2
          let image := codec.encode ⟨w,fits,good⟩
          some [u,packTarget narrow selected.candidate.output image,pack (codec.decode image).val]
        else none
      else none
    | .images pairs => pairs.filterMap fun (u,v) =>
      (readTarget narrow selected.candidate.output v).map fun w =>
        [u,packTarget narrow selected.candidate.output w,pack (codec.decode w).val]
  Lean.Json.mkObj [
    ("mode", Lean.toJson (budgetName selected.mode)),
    ("graph", Lean.toJson (graphName selected.graph)),
    ("clauses", Lean.toJson (f.clauses.map (List.map signed))),
    ("size", Lean.toJson [f.n, f.clauses.length, (f.clauses.map List.length).sum, TightCoverCNF.width f]),
    ("words", Lean.toJson words)]
'''


def budget_cases():
    parameters = ((0, 0), (1, 1), (2, 1), (6, 3), (9, 3), (10, 4), (13, 2), (17, 14), (5, 2**127))
    for (slots, bound), narrow, request in product(parameters, (False, True), ENCODINGS):
        yield slots, bound, narrow, request


def graph_cases():
    two_cycle = Graph(4, ((0, 1), (1, 0), (1, 2), (2, 3)), True)
    chorded = Graph(5, ((0, 1), (0, 2), (1, 2), (2, 3), (3, 4), (1, 4)), False)
    ring = Graph(6, tuple((i, (i+1) % 6) for i in range(6)), True)
    for kind in KINDS:
        directed = kind.startswith('directed-')
        source = GraphDeletion(two_cycle if directed else chorded, 2, kind)
        for request, graph, narrow in product(ENCODINGS, GRAPH_ENCODINGS, (False, True)):
            yield 'complete_search', source, request, graph, narrow
        path = Graph(4, ((0, 1), (1, 2), (2, 3)), directed)
        source = GraphDeletion(path, 2, kind)
        for request, narrow in product(ENCODINGS, (False, True)):
            yield 'budget_only', source, request, 'auto', narrow
        pairs = permutations(range(7), 2) if directed else combinations(range(7), 2)
        edges = tuple(pair for pair in pairs if not (directed and pair == (0, 1)))
        bound = 2 if kind.endswith('arc-set') else (6 if directed else 5)
        source = GraphDeletion(Graph(7, edges, directed), bound, kind)
        for graph, narrow in product(('cycles', 'auto'), (False, True)):
            yield 'bounded_search_exhausted', source, 'direct', graph, narrow
    for narrow in (False, True):
        yield 'width_changes_budget', GraphDeletion(ring, 3, 'directed-feedback-vertex-set'), 'auto', 'auto', narrow
        yield 'inactive_128_bit', GraphDeletion(ring, 2**127, 'directed-feedback-vertex-set'), 'auto', 'auto', narrow
    switch = (
        (0, 1), (0, 5), (0, 6), (1, 0), (1, 2), (1, 3), (1, 4), (1, 5), (2, 1), (2, 3),
        (2, 4), (2, 5), (3, 0), (3, 1), (3, 4), (3, 5), (3, 6), (4, 0), (4, 1), (4, 2),
        (4, 3), (4, 5), (4, 6), (5, 1), (5, 2), (5, 4), (5, 6), (6, 0), (6, 1), (6, 3),
    )
    source = GraphDeletion(Graph(7, switch, True), 2, 'directed-feedback-arc-set')
    for narrow in (False, True):
        yield 'width_changes_graph', source, 'direct', 'auto', narrow


@lru_cache(maxsize=24)
def source_words(source):
    return target_census(source, independent=True)


def stress_profile(name):
    return name in ('bounded_search_exhausted', 'width_changes_graph')


def encoded_rows(source, reduction):
    for w in sorted(source_words(source), key=code):
        image = reduction.encode(w)
        yield [code(w), code(image), code(reduction.decode(image))]


def graph_call(name, source, request, graph, narrow):
    if stress_profile(name):
        # Check each independently enumerated image against Lean's signed
        # tape. The decoder and its inverse law identify the unique extension.
        reduction = deletion_to_cnf(source, width_three=narrow, cardinality_encoding=request, graph_encoding=graph)
        pairs = [(u, v) for u, v, _ in encoded_rows(source, reduction)]
        probe = f'(.images {pairs})'
    else:
        probe = f'(.masks {list(range(1 << source.slots))})'
    if graph != 'reachability':
        assert cycle_clauses(source.graph, source.kind) is not None or name == 'bounded_search_exhausted'
    assert cover_view(source) is None or name == 'budget_only'
    return (f'graphReport (n:={source.graph.nvertices}) .{LEAN_KINDS[source.kind]} '
            f'{edge_tape(source.graph.edges)} {source.threshold} .{request} .{graph} '
            f'{str(narrow).lower()} {probe} (by decide) (by decide) (by decide)')


def score(formula):
    return tuple(formula.parameters[key] for key in ('L', 'n', 'm', 'k'))


@lru_cache(maxsize=24)
def budget_scores(n, k, narrow):
    results = []
    if k<n:
        for name, encode in (('binary', binary), ('direct', direct), ('unary', unary)):
            if name == 'direct' and comb(n, k+1)>max(1, n*n):
                continue
            circuit = ArithmeticCircuit(n, constant=True, width_three=narrow)
            encode(Logic(circuit), tuple(range(1, n+1)), k)
            results.append([name, list(score(circuit))])
    return results


@lru_cache(maxsize=32)
def complete_models(target):
    if target.nvars <= 12:
        return sat_words(target.nvars, target.clauses)
    return {code(w) for w in models(target)}


def compare(name, source, request, graph, narrow, checked):
    reg = deletion_to_cnf(source, width_three=narrow, cardinality_encoding=request, graph_encoding=graph)
    formula = reg.target
    mode = choose(source.slots, source.threshold, narrow, request) if source.threshold < source.slots else 'direct'
    good = source.accepts((False,)*source.slots)
    complete = cycle_clauses(source.graph, source.kind) is not None
    if good:
        selected = 'budget'
    elif not complete:
        selected = 'reachability'
    elif graph == 'auto':
        choices = ('cycles', 'reachability')
        selected = min(choices, key=lambda recipe: (score(deletion_to_cnf(
            source, width_three=narrow, cardinality_encoding=request, graph_encoding=recipe).target), recipe))
        assert selected == graph_choice(source, narrow, request)
    else:
        selected = graph
    assert checked['mode'] == mode and checked['graph'] == selected, (name, source, request, graph, narrow)
    if name == 'width_changes_graph':
        assert complete and selected == ('reachability' if narrow else 'cycles')
    if name == 'width_changes_budget':
        assert mode == ('unary' if narrow else 'direct')
    sizes = [formula.parameters[k] for k in ('n', 'm', 'L', 'k')]
    assert checked['size'] == sizes and checked['clauses'] == list(map(list, formula.clauses)), (name, source, request, graph, narrow)
    expected = list(encoded_rows(source, reg))
    assert reg.counting == 'bijective' and checked['words'] == expected
    assert all(u == original for u, _, original in expected)
    witness_set = {image for _, image, _ in expected}
    assert len(witness_set) == len(expected)
    full_target = not stress_profile(name)
    if full_target:
        assert complete_models(formula) == witness_set
    return dict(name=name, kind=source.kind, budget=source.threshold, mode=mode, request=request,
                graph=graph, selected=selected, width_three=narrow, search_complete=complete,
                raw_count=len(expected), full_target=full_target, output=sizes,
                witness_check='round_trip' if full_target else 'model_projection')


def probes(lean, path, calls, batch_size, *, timeout=180):
    def run(start, batch):
        print(f'{path.stem} requests {start+1}-{start+len(batch)} of {len(calls)}', flush=True)
        path.write_text(FIXTURE + '\ndef main : IO Unit := do\n' +
                        ''.join(f'  IO.println ({call}).compress\n' for call in batch), encoding='utf-8')
        try:
            output = lean('--run', path.name, timeout=timeout)
        except TimeoutExpired as error:
            if len(batch) == 1:
                raise RuntimeError(f'{path.stem} request {start+1} exceeded the replay limit') from error
            middle = len(batch)//2
            yield from run(start, batch[:middle])
            yield from run(start+middle, batch[middle:])
        else:
            yield from map(json.loads, output.splitlines())

    for start in range(0, len(calls), batch_size):
        yield from run(start, calls[start:start+batch_size])


def graph_reports(lean, work, fixtures):
    pending = []

    def small():
        cases = tuple(pending)
        pending.clear()
        calls = [graph_call(*case) for case in cases]
        yield from zip(cases, probes(lean, work/'FallbackFixture.lean', calls, 6), strict=True)

    for case in fixtures:
        name, source, request, graph, narrow = case
        if not stress_profile(name):
            pending.append(case)
            continue
        yield from small()
        print(f'Replaying {source.kind} {name} with {request}, {graph}, width three={narrow}', flush=True)
        rows = probes(lean, work/'DenseFallbackFixture.lean', [graph_call(*case)], 1)
        yield from ((case, row) for row in rows)
    yield from small()


def replay(lean, work):
    budgets = tuple(budget_cases())
    calls = [f'codeReport {n} {k} {str(narrow).lower()} .{req}' for n, k, narrow, req in budgets]
    for (n, k, narrow, request), row in zip(budgets, probes(lean, work/'BudgetSelectorFixture.lean', calls, 8), strict=True):
        mode, rows = (choose(n, k, narrow, request), comb(n, k+1)) if k<n else ('direct', 0)
        expected = dict(mode=mode, rows=rows, scores=budget_scores(n, k, narrow))
        assert row == expected, (n, k, narrow, request, row, expected)
    print(f'Checked {len(budgets)} budget choices. Replaying full fallback tapes.', flush=True)
    checks = [compare(*case, row) for case, row in graph_reports(lean, work, graph_cases())]
    return dict(budget_choices=len(budgets), graph_recipe_requests=len(checks),
                complete_targets=sum(r['full_target'] for r in checks),
                exact_round_trips=sum(r['raw_count'] for r in checks if r['witness_check'] == 'round_trip'),
                exact_model_projections=sum(r['raw_count'] for r in checks if r['witness_check'] == 'model_projection'),
                exhausted_searches=sum(not r['search_complete'] for r in checks), checks=checks)


def main():
    here = Path(__file__).resolve().parent
    names = ('check_tight_cover.py', 'cover_probe.py', 'verify_cycle_search.py', 'verify_tight_cnf.py')
    inputs = [Path(__file__).resolve(), *(here/name for name in names)]
    inputs.extend(ROOT/name for name in (
        'graphs.py', 'model.py', 'circuits.py', 'solvers.py', 'encodings/deletion_cnf.py',
        'encodings/cardinality.py', 'encodings/logic.py', 'encodings/functional.py',
        'encodings/binary_domains.py', 'families/deletions.py', 'families/deletion_views.py',
        'transforms/deletions.py',
    ))
    selected = ('DeletionFallbackSelector', 'DeletionBudgetSelection', 'DeletionFallbackCNF')
    verify((), selected, inputs, replay, 'graph-deletion-fallback-cnf-lean.json')


if __name__ == '__main__':
    main()
