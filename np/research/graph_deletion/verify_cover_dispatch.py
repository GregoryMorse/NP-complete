"""Replay the unified tight graph-only branch against the registered encoders."""

import json
from itertools import product
from pathlib import Path
from subprocess import TimeoutExpired

from np.encodings.cardinality import ENCODINGS
from np.families.deletion_views import checked_clique_partition, cover_view
from np.families.independent_sets import indices
from np.transforms.deletions import deletion_to_cnf

from .check_tight_cover import target_census
from .cover_probe import PORT_LAYOUT, edge_tape, port_arguments
from .lean_replay import ROOT, verify
from .verify_table_cnf import production_cases
from .verify_tight_cnf import code, fixtures, sat_words


FIXTURE = r'''
import DeletionCoverDispatch
import Lean.Data.Json
open NPFormal NPFormal.TightCoverBudget NPFormal.DeletionCliqueBudget
open NPFormal.DeletionTableLayout
''' + PORT_LAYOUT + r'''

def signed {n : Nat} (l : Literal n) : Int :=
  let id : Int := l.index.val+1
  if l.positive then id else -id

def packed {n : Nat} (w : Fin n → Bool) : Nat :=
  ((List.finRange n).map (fun i => if w i then 2^i.val else 0)).sum

def tape (f : CNF) : List (List Int) :=
  [[(f.n : Int), TightCoverCNF.width f]] ++ f.clauses.map (List.map signed)

def census {W : Type} (f : CNF) (codec : WitnessEquiv W (Solutions satProblem f))
    (rawCode : W → Nat) : List (List Int) :=
  (List.range (2^f.n)).filterMap fun id =>
    let word := fun i : Fin f.n => id.testBit i.val
    if ok : f.clauses.all (fun c => c.any (fun l => l.eval word))=true then
      let raw := codec.decode ⟨word,(PalomarBridge.satisfied_iff_all f word).mpr ok⟩
      some [Int.ofNat id,Int.ofNat (rawCode raw),Int.ofNat (packed (codec.encode raw).val)]
    else none

def describe {W : Type} (e : DeletionCoverDispatch.Encoding W) (rawCode : W → Nat) :
    List (List (List Int)) :=
  [[[if e.table then 1 else 0]],tape e.flat,tape e.narrow.val,
    census e.flat e.flatWitnesses rawCode,census e.narrow.val e.narrowWitnesses rawCode]

def readOwner {n q : Nat} (ids : List (Fin (q+1))) (i : Fin n) : Fin (q+1) :=
  ids[i.val]?.getD 0

def withPartition {n q : Nat} (edges : Edges n) (ids : List (Fin (q+1)))
    (run : (q+1≤n) → cliques edges (readOwner ids) → Option (List (List (List Int)))) :
    Option (List (List (List Int))) :=
  if fits : q+1≤n then
    if ids.length == n then
      if checked : (allFin fun a => allFin fun b =>
          decide (a≠b → readOwner ids a=readOwner ids b → adjacent edges a b))=true then
        run fits (fun a b => of_decide_eq_true ((all_fin _).mp ((all_fin _).mp checked a) b))
      else none
    else none
  else none

def fan {m q : Nat} (raw : Edges m) (ids : List (Fin (q+1))) (mode : DeletionFan.Mode) :
    Option (List (List (List Int))) :=
  withPartition (DeletionFanParser.base raw) ids fun fits cl =>
    let budget := (DeletionFanParser.coreLabels raw).length-(q+1)
    if pos : 1≤budget then
      if ok : DeletionFanParser.checked raw budget (some (readOwner ids))=true then
        some (describe (DeletionCoverDispatch.parsedFan raw (readOwner ids) fits cl pos ok mode)
          (fun w => packed w.val))
      else none
    else none

def ports {m n q : Nat} (raw : Edges (m+1)) (base : Edges n) (labels : Edges (m+1))
    (ids : List (Fin (q+1))) : Option (List (List (List Int))) :=
  withPortLayout raw base labels fun p layout vertex arc =>
    withPartition p.edges ids fun fits cl =>
      let budget := n-(q+1)
      if pos : 1≤budget then
        if ok : DeletionProductionViews.portCheck layout raw vertex arc budget (some (readOwner ids))=true then
          some (describe (DeletionCoverDispatch.certifiedPorts layout raw vertex arc (readOwner ids) fits cl pos ok)
            (fun w => packed w.val))
        else none
    else none

def reciprocal {m q : Nat} (raw : Edges m) (ids : List (Fin (q+1))) : Option (List (List (List Int))) :=
  withPartition (DeletionBidirectedView.base raw) ids fun fits cl =>
    if ok : DeletionBidirectedView.checked raw=true then
      some (describe (DeletionCoverDispatch.bidirected raw ok (readOwner ids) cl fits)
        (fun w => packed w.val))
    else none
'''


def prepare(source):
    view = cover_view(source)
    assert view is not None
    checked = checked_clique_partition(view.conflicts)
    assert checked is not None
    groups, _ = checked
    assert source.threshold == len(view.original) - len(groups) > 0
    owners = [None] * len(view.original)
    for group_id, group in enumerate(groups):
        for vertex in indices(group):
            owners[vertex] = group_id
    assert None not in owners
    args = f'(m:={source.graph.nvertices}) (q:={len(groups)-1}) {edge_tape(source.graph.edges)} {owners}'
    if source.kind == 'directed-feedback-arc-set':
        return f'ports (q:={len(groups)-1}) {port_arguments(source, view)} {owners}'
    if source.kind == 'directed-feedback-vertex-set':
        return f'reciprocal {args}'
    mode = 'forest' if source.kind == 'feedback-vertex-set' else 'oddCycle'
    return f'fan {args} .{mode}'


def compare(name, source, table, row):
    assert row is not None, name
    branch, flat, narrow, flat_words, narrow_words = row
    assert branch == [[int(table)]], name
    raw = target_census(source, independent=True)
    parameters = {}
    for width_three, tape, observed in ((False, flat, flat_words), (True, narrow, narrow_words)):
        reduction = deletion_to_cnf(source, width_three=width_three)
        f = reduction.target
        assert reduction.counting == 'bijective', name
        assert tape == [[f.nvars, f.parameters['k']], *map(list, f.clauses)], name
        emitted = {code(reduction.encode(mask)): code(mask) for mask in raw}
        assert len(emitted) == len(raw), name
        assert sat_words(f.nvars, f.clauses) == emitted.keys(), name
        assert observed == [[target, mask, target] for target, mask in sorted(emitted.items())], name
        assert all(reduction.decode(reduction.encode(mask)) == mask for mask in raw), name
        for graph, cardinality in product(('cycles', 'reachability'), ENCODINGS):
            candidate = deletion_to_cnf(source, width_three=width_three, graph_encoding=graph,
                                        cardinality_encoding=cardinality)
            assert candidate.target == f and candidate.counting == 'bijective', (name, graph, cardinality)
            for mask in raw:
                word = candidate.encode(mask)
                assert emitted.get(code(word)) == code(mask) and candidate.decode(word) == mask, (name, graph, cardinality)
        parameters['3sat' if width_three else 'sat'] = [f.parameters[k] for k in ('n', 'm', 'L', 'k')]
    return dict(fixture=name, kind=source.kind, table=table, count=len(raw),
                dense_table=table and 2*len(raw) > 1 << parameters['sat'][0], parameters=parameters)


def replay(lean, work):
    cases = [(name, source, False) for name, source in fixtures() if source.slots]
    cases.extend((name, source, True) for name, _, _, source, _ in production_cases())
    checks = []
    for offset in range(0, len(cases), 2):
        batch = cases[offset:offset + 2]
        probe = work / f'DispatchFixtures{offset // 2 + 1}.lean'
        probe.write_text(FIXTURE + '\ndef main : IO Unit := do\n' +
                         ''.join(f'  IO.println (Lean.toJson ({prepare(source)})).compress\n'
                                 for _, source, _ in batch), encoding='utf-8')
        labels = ', '.join(case[0] for case in batch)
        print(f'Replaying {labels}', flush=True)
        try:
            rows = map(json.loads, lean('--run', probe.name, timeout=360).splitlines())
        except TimeoutExpired as error:
            completed = len((error.output or b'').splitlines())
            raise RuntimeError(f'tight-cover replay timed out for {labels} after {completed} completed profiles') from error
        checks.extend(compare(name, source, table, row)
                      for (name, source, table), row in zip(batch, rows, strict=True))
    return dict(profiles=len(checks), table_profiles=sum(row['table'] for row in checks),
                dense_table_profiles=sum(row['dense_table'] for row in checks),
                registered_recipe_profiles=len(checks)*4*len(ENCODINGS),
                complete_raw_censuses=len(checks), exact_round_trips=2*sum(row['count'] for row in checks),
                checks=checks)


def main():
    here = Path(__file__).resolve().parent
    inputs = [Path(__file__).resolve(), *(here / name for name in (
        'check_tight_cover.py', 'cover_probe.py', 'verify_tight_cnf.py', 'verify_table_cnf.py', 'verify_graph_views.py',
    ))]
    inputs.extend(ROOT / name for name in (
        'circuits.py', 'model.py', 'graphs.py', 'encodings/cardinality.py', 'encodings/deletion_layout.py', 'encodings/deletion_cnf.py',
        'encodings/local_tuples.py', 'families/deletion_views.py', 'families/deletions.py',
        'families/independent_sets.py', 'families/cover_tables.py', 'transforms/deletions.py', 'reductions.py',
    ))
    verify((), ('DeletionCoverDispatch', 'TightCoverCNF', 'DeletionTableCNF', 'DeletionTableOptimum'),
           inputs, replay, 'graph-deletion-cover-dispatch-lean.json')


if __name__ == '__main__':
    main()
