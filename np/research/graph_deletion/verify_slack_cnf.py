"""Replay the slack cover compiler with every registered recipe."""

import json
from itertools import combinations, product
from math import comb
from pathlib import Path
from subprocess import TimeoutExpired

from np.encodings.cardinality import ENCODINGS, choose
from np.families.deletion_views import checked_clique_partition, cover_view
from np.families.deletions import GraphDeletion
from np.graphs import Graph
from np.solvers import models
from np.transforms.deletions import deletion_to_cnf

from .check_tight_cover import target_census
from .cover_probe import PORT_LAYOUT, edge_tape, port_arguments
from .lean_replay import ROOT, verify
from .verify_graph_views import raw_ports
from .verify_tight_cnf import code, sat_words


FIXTURE = r'''
import DeletionSlackOptimum
import Lean.Data.Json
open NPFormal NPFormal.TightCoverBudget
open NPFormal.DeletionReachBudget (Mode)
''' + PORT_LAYOUT + r'''

def signed {n : Nat} (l : Literal n) : Int :=
  let id : Int := l.index.val+1
  if l.positive then id else -id

def packed {n : Nat} (w : Fin n → Bool) : Nat :=
  ((List.finRange n).map (fun i => if w i then 2^i.val else 0)).sum

def tape (f : CNF) : List (List Int) :=
  [[(f.n : Int), TightCoverCNF.width f]] ++ f.clauses.map (List.map signed)

def sourceMasks {n s : Nat} (edges : Edges n) (core : Fin n → Fin s) (k : Nat) (codes : List Nat) :
    List {w // covers edges (w ∘ core) ∧ selectedCount w≤k} :=
  let groups := DeletionSlackCNF.groups edges core
  codes.filterMap fun u =>
    let w := fun i : Fin s => u.testBit i.val
    if ok : selectedCount w≤k ∧ groups.all (fun r => r.any w)=true then
      some ⟨w,(DeletionSlackCNF.hits_iff edges core w).mp (List.all_eq_true.mp ok.2),ok.1⟩
    else none

def census {W : Type} {s : Nat} {P : (Fin s → Bool) → Prop} (f : CNF)
    (view : WitnessEquiv W {w // P w}) (reduction : WitnessEquiv W (Solutions satProblem f))
    (sources : List {w // P w}) : List (List Nat) :=
  sources.map fun src =>
    let img := reduction.encode (view.decode src)
    [packed src.val,packed img.val,packed (view.encode (reduction.decode img)).val]

abbrev Report := List (List (List Int))

def describe {W : Type} {n s : Nat} (edges : Edges n) (core : Fin n → Fin s) (k : Nat)
    (view : WitnessEquiv W {w // covers edges (w ∘ core) ∧ selectedCount w≤k})
    (dispatch : Mode → Mode → DeletionCoverDispatch.Encoding W) (modes : List (Mode × Mode))
    (codes : List Nat) :
    List Report :=
  let sources := sourceMasks edges core k codes
  modes.map fun (flat,narrow) =>
    let out := dispatch flat narrow
    [tape out.flat,tape out.narrow.val,
      (census out.flat view out.flatWitnesses sources).map (List.map Int.ofNat),
      (census out.narrow.val view out.narrowWitnesses sources).map (List.map Int.ofNat)]

def fan {m : Nat} (raw : Edges m) (k : Nat) (mode : DeletionFan.Mode) (modes : List (Mode × Mode))
    (codes : List Nat) :
    Option (List Report) :=
  let owner : Option (Fin (DeletionFanParser.coreLabels raw).length → Fin 0) := none
  if ok : DeletionFanParser.checked raw k owner=true then
    some (describe (DeletionFanParser.base raw) (DeletionFanParser.coreLabels raw).get k
      (DeletionFanParser.witnesses raw k owner ok mode)
      (DeletionSlackCNF.parsedFan raw k owner ok mode) modes codes)
  else none

def ports {m n : Nat} (raw : Edges (m+1)) (base : Edges n) (labels : Edges (m+1))
    (k : Nat) (modes : List (Mode × Mode)) (codes : List Nat) : Option (List Report) :=
  withPortLayout raw base labels fun p layout vertex arc =>
    let owner : Option (Fin n → Fin 0) := none
    if ok : DeletionProductionViews.portCheck layout raw vertex arc k owner=true then
      some (describe p.edges (fun v => arc (.internal v)) k
        (DeletionProductionViews.portWitnesses layout raw vertex arc k owner ok)
        (DeletionSlackCNF.certifiedPorts layout raw vertex arc k owner ok) modes codes)
    else none

def reciprocal {m : Nat} (arcs : Edges m) (k : Nat) (modes : List (Mode × Mode)) (codes : List Nat) :
    Option (List Report) :=
  if ok : DeletionBidirectedView.checked arcs=true then
    some (describe (DeletionBidirectedView.base arcs) id k
      (DeletionSlackCNF.bidirectedView arcs ok k) (DeletionSlackCNF.bidirected arcs ok k) modes codes)
  else none
'''


def cases():
    edge = ((0, 1),)
    fan = Graph(5, ((1, 4), *((1, v) for v in (0, 2, 3)), *((4, v) for v in (0, 2, 3))), False)
    bidirected = Graph(4, ((0, 3), (3, 0)), True)
    yield 'relabelled_fan', GraphDeletion(fan, 2, 'feedback-vertex-set')
    yield 'relabelled_odd_cycle_fan', GraphDeletion(fan, 2, 'odd-cycle-transversal')
    yield 'asymmetric_detour_only_ports', GraphDeletion(
        raw_ports(2, edge, {(0, 1): (True, 2), (1, 0): (False, 3)}), 2, 'directed-feedback-arc-set')
    for k in (2, 3, 4, 2**127):
        yield f'bidirected_{k}', GraphDeletion(bidirected, k, 'directed-feedback-vertex-set')
    yield 'width_changes_auto_recipe', GraphDeletion(
        Graph(6, ((0, 5), (5, 0), (1, 4), (4, 1)), True), 3, 'directed-feedback-vertex-set')
    yield 'direct_cutoff', GraphDeletion(
        Graph(10, ((0, 7), (7, 0), (1, 9), (9, 1)), True), 4, 'directed-feedback-vertex-set')


def recipes(source):
    n, k = source.slots, source.threshold
    grouped = {}
    for requested in ENCODINGS:
        if k >= n:
            mode = 'direct' if requested == 'auto' else requested
            pair = mode, mode
        else:
            pair = tuple(choose(n, k, width_three, requested) for width_three in (False, True))
        grouped.setdefault(pair, []).append(requested)
    return grouped


def candidate_codes(source):
    n, k = source.slots, source.threshold
    if n <= 6 or k >= n:
        return list(range(1 << n))
    # Exhaust every mask within the budget, plus exact over-budget boundaries.
    budget = [sum(1 << i for i in selected)
              for size in range(k+1) for selected in combinations(range(n), size)]
    return sorted(set(budget + [(1 << (k+1))-1, (1 << n)-1]))


def prepare(source, choices, codes):
    view = cover_view(source)
    assert view is not None
    checked = checked_clique_partition(view.conflicts)
    assert checked is not None and 0 <= len(view.original) - len(checked[0]) < source.threshold
    modes = '[' + ', '.join(f'(.{flat},.{narrow})' for flat, narrow in choices) + ']'
    suffix = f'{modes} {codes}'
    if source.kind == 'directed-feedback-arc-set':
        return f'ports {port_arguments(source, view)} {source.threshold} {suffix}'
    args = f'(m:={source.graph.nvertices}) {edge_tape(source.graph.edges)} {source.threshold}'
    if source.kind == 'directed-feedback-vertex-set':
        return f'reciprocal {args} {suffix}'
    mode = 'forest' if source.kind == 'feedback-vertex-set' else 'oddCycle'
    return f'fan {args} .{mode} {suffix}'


def compare(name, source, requested, observed, raw):
    flat, narrow, flat_words, narrow_words = observed
    ordered_raw = sorted(raw, key=code)
    results = []
    for width_three, tape, witnesses in ((False, flat, flat_words), (True, narrow, narrow_words)):
        reduction = deletion_to_cnf(source, width_three=width_three, graph_encoding='cycles',
                                    cardinality_encoding=requested[0])
        target = reduction.target
        assert tape == [[target.nvars, target.parameters['k']], *map(list, target.clauses)], name
        if source.threshold >= source.slots:
            view = cover_view(source)
            assert tuple(tuple(view.original[i]+1 for i in edge) for edge in view.edges) == target.clauses, name
            assert target.nvars == source.slots, name
        coded = {code(w): code(reduction.encode(w)) for w in ordered_raw}
        assert len(set(coded.values())) == len(raw), name
        assert witnesses == [[u, coded[u], u] for u in coded], name
        complete = 'valuations' if target.nvars <= 12 else 'SAT models'
        actual = (sat_words(target.nvars, target.clauses) if target.nvars <= 12 else
                  {code(w) for w in models(target)})
        assert actual == set(coded.values()), name
        for mode, graph in product(requested, ('cycles', 'reachability')):
            candidate = deletion_to_cnf(source, width_three=width_three, graph_encoding=graph,
                                        cardinality_encoding=mode)
            assert candidate.target == target and candidate.counting == 'bijective', (name,mode,graph)
            for w in ordered_raw:
                img = candidate.encode(w)
                assert code(img) == coded[code(w)] and candidate.decode(img) == w, (name,mode,graph)
        results.append(dict(width_three=width_three, count=len(raw), exhaustive=complete,
                            parameters=[target.parameters[k] for k in ('n', 'm', 'L', 'k')]))
    return results


def observe(lean, probe, name, source, choices, codes):
    results = None
    batches = 0
    batch_size = 24 if len(codes) > 128 else 64
    for offset in range(0, len(codes), batch_size):
        call = prepare(source, choices, codes[offset:offset+batch_size])
        probe.write_text(FIXTURE + '\ndef main : IO Unit := do\n' +
                         f'  IO.println (Lean.toJson ({call})).compress\n', encoding='utf-8')
        print(f'Replaying {name}, mask batch {batches+1}', flush=True)
        try:
            chunk = json.loads(lean('--run', probe.name, timeout=300))
        except TimeoutExpired as error:
            raise RuntimeError(f'slack-cover replay timed out for {name} at mask offset {offset}') from error
        assert chunk is not None and len(chunk) == len(choices), name
        if results is None:
            results = chunk
        else:
            for existing, partial in zip(results, chunk, strict=True):
                assert existing[:2] == partial[:2], (name, offset)
                existing[2].extend(partial[2])
                existing[3].extend(partial[3])
        batches += 1
    assert results is not None, name
    return results, batches


def replay(lean, work):
    reports = []
    for i, (name, source) in enumerate(cases()):
        choices = recipes(source)
        codes = candidate_codes(source)
        results, batches = observe(lean, work / f'SlackFixture{i+1}.lean', name, source, choices, codes)
        raw = target_census(source, independent=True)
        options = [dict(effective=list(pair), requests=requested,
                        outputs=compare(name, source, requested, row, raw))
                   for (pair, requested), row in zip(choices.items(), results, strict=True)]
        no_direct = comb(source.slots, source.threshold+1) > max(1, source.slots**2)
        if no_direct:
            assert all('direct' not in option['effective'] for option in options), name
        if name == 'width_changes_auto_recipe':
            assert 'auto' in choices['direct', 'unary'], name
        reports.append(dict(fixture=name, kind=source.kind, slots=source.slots, budget=source.threshold,
                            candidate_masks=len(codes), mask_batches=batches, count=len(raw),
                            direct_cutoff=no_direct, recipes=options))
    targets = [p for report in reports for recipe in report['recipes'] for p in recipe['outputs']]
    return dict(raw_profiles=len(reports), typed_targets=len(targets),
                registered_recipe_profiles=len(reports)*4*len(ENCODINGS),
                exact_round_trips=sum(p['count'] for p in targets),
                complete_valuation_censuses=sum(p['exhaustive']=='valuations' for p in targets),
                complete_sat_model_sets=sum(p['exhaustive']=='SAT models' for p in targets),
                direct_cutoff_profiles=sum(r['direct_cutoff'] for r in reports),
                vacuous_budget_profiles=sum(r['budget']>=r['slots'] for r in reports), checks=reports)


def main():
    here = Path(__file__).resolve().parent
    inputs = [Path(__file__).resolve(), *(here / name for name in (
        'check_tight_cover.py', 'cover_probe.py', 'verify_graph_views.py', 'verify_tight_cnf.py',
    ))]
    inputs.extend(ROOT / name for name in (
        'circuits.py', 'model.py', 'graphs.py', 'solvers.py',
        'encodings/cardinality.py', 'encodings/binary_domains.py', 'encodings/deletion_cnf.py',
        'encodings/logic.py', 'encodings/functional.py', 'families/deletion_views.py',
        'families/deletions.py', 'families/independent_sets.py', 'transforms/deletions.py',
    ))
    verify((), ('DeletionSlackCNF', 'DeletionSlackOptimum'), inputs, replay, 'graph-deletion-slack-cnf-lean.json')


if __name__ == '__main__':
    main()
