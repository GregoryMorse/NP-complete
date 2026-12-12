"""Replay signed graph-deletion dispatch and the tight core projection."""

import json
from itertools import combinations, product
from pathlib import Path
from subprocess import TimeoutExpired

from np.encodings.deletion_cnf import cycle_clauses, graph_choice
from np.families.cover_tables import recognize
from np.families.deletion_views import checked_clique_partition, cover_view
from np.families.deletions import GraphDeletion, KINDS
from np.families.independent_sets import indices
from np.graphs import Graph
from np.transforms.deletions import deletion_to_cnf

from .cover_probe import PORT_LAYOUT, port_arguments
from .lean_replay import ROOT, verify
from .verify_fallback_cnf import FIXTURE, code, complete_models, edge_tape, graph_cases, source_words
from .verify_cycle_search import LEAN_KINDS
from .verify_slack_cnf import cases as slack_cases
from .verify_tight_cnf import fixtures as tight_fixtures


SIGNED_FIXTURE = 'import DeletionSignedForestInput\n' + FIXTURE + PORT_LAYOUT + r'''
open DeletionSignedCNF (SignedSource Branch checkedPartition reciprocal)

def branchName : Branch → String
  | .negative => "negative"
  | .empty => "empty"
  | .zero => "zero"
  | .belowFloor => "below_floor"
  | .tightTable => "tight_table"
  | .tightClauses => "tight_clauses"
  | .slackCover => "slack_cover"
  | .budgetOnly => "budget_only"
  | .cycles => "cycles"
  | .reachability => "reachability"

theorem cleanGraph {n : Nat} (kind : Kind) (es : Edges n)
    (clean : es.all (fun e => decide (e.1≠e.2))=true) (simple : es.Nodup)
    (ordered : kind=.forest → es.all (fun e => decide (e.1<e.2))=true) : Clean kind es :=
  ⟨DeletionCycleIncidence.loop_test es clean,simple,fun h =>
    ⟨simple,fun e mem => of_decide_eq_true (List.all_eq_true.mp (ordered h) e mem)⟩⟩

def described {W : Type} (narrow : Bool) (out : DeletionSignedCNF.Selection W narrow)
    (words : List (List Nat)) : Lean.Json :=
  let f := tape narrow out.candidate.output
  Lean.Json.mkObj [("branch", Lean.toJson (branchName out.branch)),
    ("clauses", Lean.toJson (f.clauses.map (List.map signed))),
    ("size", Lean.toJson [f.n, f.clauses.length, (f.clauses.map List.length).sum, TightCoverCNF.width f]),
    ("words", Lean.toJson words)]

def signedData {n : Nat} (kind : Kind) (es : Edges n) (shape : Clean kind es)
    (k : Int) (narrow : Bool) (probe : Probe)
    (out : DeletionSignedCNF.Selection (SignedSource kind es k) narrow) : Lean.Json :=
  let count := slots n es.length kind
  let codec := out.candidate.witnesses
  let pairs : List (List Nat) := match probe with
    | .images pairs => pairs.filterMap fun (u,v) =>
      (readTarget narrow out.candidate.output v).map fun w =>
        [u,packTarget narrow out.candidate.output w,pack (codec.decode w).val]
    | .masks codes =>
      let check := reachState kind es count .direct false
      codes.filterMap fun (u : Nat) =>
        let w := fun i : Fin count => u.testBit i.val
        if fits : (TightCoverBudget.selectedCount w : Int) ≤ k then
          if live : MemoizedPrograms.valid check.script w=true then
            let valid := Eq.mp (congrArg (·=true) (MemoizedPrograms.valid_correct check.script w)) live
            let good := ((reach_valid kind es shape count .direct false w).mp valid).2
            let image := codec.encode ⟨w,good,fits⟩
            some [u,packTarget narrow out.candidate.output image,pack (codec.decode image).val]
          else none
        else none
  described narrow out pairs

def plainSigned {n : Nat} (kind : Kind) (es : Edges n) (k : Int)
    (budget : BudgetRequest) (graph : GraphRequest) (narrow : Bool) (probe : Probe)
    (clean : es.all (fun e => decide (e.1≠e.2))=true) (simple : es.Nodup)
    (ordered : kind=.forest → es.all (fun e => decide (e.1<e.2))=true) : Lean.Json :=
  let shape := cleanGraph kind es clean simple ordered
  let out := DeletionSignedCNF.compile kind es shape k (fun _ => none) budget graph narrow
  signedData kind es shape k narrow probe out

def reciprocalSigned {n q : Nat} (es : Edges n) (ids : List (Fin (q+1))) (k : Int)
    (budget : BudgetRequest) (graph : GraphRequest) (narrow : Bool) (probe : Probe)
    (clean : es.all (fun e => decide (e.1≠e.2))=true) (simple : es.Nodup) : Lean.Json :=
  let shape := cleanGraph .directedVertex es clean simple (fun h => by cases h)
  let view := fun _ : Unit =>
    let part := if ids.length=n then
      checkedPartition (DeletionBidirectedView.base es) (fun i : Fin n => ids[i.val]?.getD 0)
    else none
    reciprocal es shape k.toNat part
  let out := DeletionSignedCNF.compile .directedVertex es shape k view budget graph narrow
  signedData .directedVertex es shape k narrow probe out

def fanBlockOwners {n q : Nat} (es : Edges n) (ids : List (Fin (q+1))) :
    Option (Fin (DeletionFanParser.coreLabels es).length → Fin (q+1)) :=
  if ids.length=(DeletionFanParser.coreLabels es).length then
    some (fun i => ids[i.val]?.getD 0)
  else none

def oddFanSigned {n q : Nat} (es : Edges n) (ids : List (Fin (q+1))) (k : Int)
    (budget : BudgetRequest) (graph : GraphRequest) (narrow : Bool) (probe : Probe)
    (clean : es.all (fun e => decide (e.1≠e.2))=true) (simple : es.Nodup) : Lean.Json :=
  let shape := cleanGraph .odd es clean simple (fun h => by cases h)
  let view := fun _ : Unit =>
    let blocks := fanBlockOwners es ids
    if ok : DeletionFanParser.checked es k.toNat blocks=true then
      some (DeletionSignedCoverInputs.oddFan es shape k.toNat blocks ok
        (blocks.bind (checkedPartition (DeletionFanParser.base es))))
    else none
  let out := DeletionSignedCNF.compile .odd es shape k view budget graph narrow
  signedData .odd es shape k narrow probe out

def forestFanSigned {n q : Nat} (es : Edges n) (ids : List (Fin (q+1))) (k : Int)
    (budget : BudgetRequest) (graph : GraphRequest) (narrow : Bool) (probe : Probe)
    (clean : es.all (fun e => decide (e.1≠e.2))=true) (simple : es.Nodup)
    (ordered : es.all (fun e => decide (e.1<e.2))=true) : Lean.Json :=
  let shape := cleanGraph .forest es clean simple (fun _ => ordered)
  let view := fun _ : Unit =>
    let blocks := fanBlockOwners es ids
    if ok : DeletionFanParser.checked es k.toNat blocks=true then
      some (DeletionSignedForestInput.forestFan es shape k.toNat blocks ok
        (blocks.bind (checkedPartition (DeletionFanParser.base es))))
    else none
  let out := DeletionSignedCNF.compile .forest es shape k view budget graph narrow
  signedData .forest es shape k narrow probe out

def signedPorts {m n q : Nat} (raw : Edges (m+1)) (base : Edges n) (labels : Edges (m+1))
    (ids : List (Fin (q+1))) (k : Int)
    (budget : BudgetRequest) (graph : GraphRequest) (narrow : Bool) (probe : Probe)
    (clean : raw.all (fun e => decide (e.1≠e.2))=true) (simple : raw.Nodup) : Lean.Json :=
  let shape := cleanGraph .directedArc raw clean simple (fun h => by cases h)
  let view := fun _ : Unit =>
    withPortLayout raw base labels fun p layout vertex arc =>
      let owner := fun i : Fin n => ids[i.val]?.getD 0
      let blocks := if ids.length=n then some owner else none
      if ok : DeletionProductionViews.portCheck layout raw vertex arc k.toNat blocks=true then
        some (DeletionSignedCoverInputs.ports layout raw shape vertex arc k.toNat blocks ok
          (blocks.bind (checkedPartition p.edges)))
      else none
  let out := DeletionSignedCNF.compile .directedArc raw shape k view budget graph narrow
  signedData .directedArc raw shape k narrow probe out

def compact (narrow : Bool) : Lean.Json :=
  let edges : Edges 2 := [(0,1)]
  let core := fun i : Fin 2 => if i=0 then (3 : Fin 5) else 1
  let inj : Function.Injective core := by
    change ∀ a b : Fin 2, core a=core b → a=b
    decide
  let owner := fun _ : Fin 2 => (0 : Fin 1)
  let view : DeletionSignedCNF.CoverView (DeletionCoverSlots.Raw edges core 1) 5 1 :=
    ⟨2,edges,core,inj,WitnessEquiv.refl _,checkedPartition edges owner⟩
  let chosen := DeletionSignedCNF.coverDispatch view .auto narrow
  let codec := chosen.candidate.witnesses
  let tested : List (List Nat) := (List.range 32).filterMap fun (u : Nat) =>
    let w := fun i : Fin 5 => u.testBit i.val
    if fits : TightCoverBudget.selectedCount w ≤ 1 then
      if hit : w 3=true ∨ w 1=true then
        let good : TightCoverBudget.covers edges (w ∘ core) := by
          intro e member
          have eq : e=(0,1) := List.mem_singleton.mp member
          subst e
          simpa [Function.comp_def,core] using hit
        let result := codec.encode ⟨w,good,fits⟩
        some [u,packTarget narrow chosen.candidate.output result,pack (codec.decode result).val]
      else none
    else none
  described narrow chosen tested
'''


def cycle_graph(kind):
    if kind.startswith('directed-'):
        return Graph(3, ((0, 1), (1, 0), (1, 2)), True)
    return Graph(3, ((0, 1), (0, 2), (1, 2)), False)


def fixtures():
    for kind in KINDS:
        directed = kind.startswith('directed-')
        path = Graph(3, ((0, 1), (1, 2)), directed)
        empty_order = 3 if kind.endswith('arc-set') else 0
        cases = (
            ('negative_empty', Graph(0, (), directed), -1),
            ('negative_wide', cycle_graph(kind), -(2**127)),
            ('empty', Graph(empty_order, (), directed), 0),
            ('zero_accept', path, 0),
            ('zero_reject', cycle_graph(kind), 0),
            ('acyclic_active', path, 1),
            ('acyclic_inactive', path, 2**127),
        )
        for label, graph, bound in cases:
            for narrow in (False, True):
                yield label, GraphDeletion(graph, bound, kind), 'auto', 'auto', narrow
    checked = set()
    for label, source, _, _, _ in graph_cases():
        if label == 'complete_search' and source.kind not in checked:
            checked.add(source.kind)
            for graph, narrow in product(('cycles', 'reachability', 'auto'), (False, True)):
                yield 'fallback', source, 'auto', graph, narrow
    for label, order, base, bound in (
        ('reciprocal_below', 3, tuple(combinations(range(3), 2)), 1),
        ('reciprocal_table', 2, ((0, 1),), 1),
        ('reciprocal_clauses', 3, ((0, 1), (1, 2)), 1),
        ('reciprocal_slack', 4, ((0, 1),), 2),
    ):
        arcs = tuple(e for a, b in base for e in ((a, b), (b, a)))
        source = GraphDeletion(Graph(order, arcs, True), bound, 'directed-feedback-vertex-set')
        for budget, narrow in product(('auto', 'direct', 'unary', 'binary'), (False, True)):
            yield label, source, budget, 'reachability', narrow
    for label, source in slack_cases():
        if label in ('relabelled_fan', 'relabelled_odd_cycle_fan', 'asymmetric_detour_only_ports'):
            for budget, narrow in product(('auto', 'unary'), (False, True)):
                yield label, source, budget, 'reachability', narrow
    for label, source in tight_fixtures():
        if label == 'triangle_fvs':
            for bound, narrow in product((1, source.threshold), (False, True)):
                yield label, GraphDeletion(source.graph, bound, source.kind), 'auto', 'reachability', narrow


def partition(source):
    view = cover_view(source)
    if view is None:
        return None, None
    groups, _ = checked_clique_partition(view.conflicts)
    return view, groups


def expected_branch(source, budget, graph, narrow):
    if source.threshold < 0:
        return 'negative'
    if not source.slots:
        return 'empty'
    if source.threshold == 0:
        return 'zero'
    if source.accepts((False,)*source.slots):
        return 'budget_only'
    view, groups = partition(source)
    if view is not None:
        floor = len(view.original)-len(groups)
        if source.threshold < floor:
            return 'below_floor'
        if source.threshold == floor:
            return 'tight_table' if recognize(view, groups) is not None else 'tight_clauses'
        return 'slack_cover'
    recipe = graph_choice(source, narrow, budget) if graph == 'auto' else graph
    return 'cycles' if recipe == 'cycles' and cycle_clauses(source.graph, source.kind) is not None else 'reachability'


def prepare(source, budget, graph, narrow):
    reduction = deletion_to_cnf(source, width_three=narrow, cardinality_encoding=budget, graph_encoding=graph)
    target = reduction.target
    words = []
    for w in sorted(source_words(source), key=code):
        image = reduction.encode(w)
        assert target.accepts(image) and reduction.decode(image) == w
        words.append([code(w), code(image), code(reduction.decode(image))])
    assert reduction.counting == 'bijective'
    assert {v for _, v, _ in words} == complete_models(target)
    assert len({v for _, v, _ in words}) == len(words)
    projected = target.nvars > 25 or source.slots > 5
    probe = (f'(.images {[(u, v) for u, v, _ in words]})' if projected else
             f'(.masks {list(range(1 << source.slots))})')
    edges = edge_tape(source.graph.edges)
    args = (f'({source.threshold}) .{budget} .{graph} '
            f'{str(narrow).lower()} {probe} (by decide) (by decide)')
    n = source.graph.nvertices
    view, groups = partition(source) if source.threshold > 0 else (None, None)
    ids = [] if view is None else [None]*len(view.original)
    if groups:
        for block, mask in enumerate(groups):
            for i in indices(mask):
                ids[i] = block
        assert None not in ids
    q = len(groups)-1 if groups else 0
    if source.kind == 'directed-feedback-vertex-set':
        call = f'reciprocalSigned (n:={n}) (q:={q}) {edges} {ids} {args}'
    elif source.kind == 'directed-feedback-arc-set' and view is not None:
        call = f'signedPorts (q:={q}) {port_arguments(source, view)} {ids} {args}'
    elif source.kind == 'odd-cycle-transversal' and view is not None:
        call = f'oddFanSigned (n:={n}) (q:={q}) {edges} {ids} {args}'
    elif source.kind == 'feedback-vertex-set' and view is not None:
        call = f'forestFanSigned (n:={n}) (q:={q}) {edges} {ids} {args} (by decide)'
    else:
        call = f'plainSigned (n:={n}) .{LEAN_KINDS[source.kind]} {edges} {args} (by decide)'
    expected = dict(branch=expected_branch(source, budget, graph, narrow),
                    clauses=list(map(list, target.clauses)),
                    size=[target.parameters[k] for k in ('n', 'm', 'L', 'k')], words=words)
    return call, expected, projected


def probes(lean, path, calls):
    path.write_text(SIGNED_FIXTURE + '\ndef main : IO Unit := do\n' +
                    ''.join(f'  IO.println ({call}).compress\n' for call in calls), encoding='utf-8')
    output = lean('--run', path.name, timeout=180)
    try:
        return list(map(json.loads, output.splitlines()))
    except json.JSONDecodeError as error:
        raise RuntimeError(f'{path.name} did not emit JSON records:\n{output[:3000]}') from error


def bounded_probes(lean, path, calls):
    try:
        return probes(lean, path, calls)
    except (RuntimeError, TimeoutExpired) as error:
        exhausted = isinstance(error, TimeoutExpired) or 'out of memory' in str(error).lower()
        if len(calls) == 1 or not exhausted:
            raise
        midpoint = len(calls) // 2
        print(f'Splitting {len(calls)} requests for the replay limits', flush=True)
        return bounded_probes(lean, path, calls[:midpoint]) + bounded_probes(lean, path, calls[midpoint:])


def replay(lean, work):
    compact = probes(lean, work/'CompactCoreFixture.lean', ['compact false', 'compact true'])
    assert len(compact) == 2
    for result in compact:
        assert result['branch'] == 'tight_table' and result['size'] == [1, 0, 0, 0]
        assert [(u,r) for u, _, r in result['words']] == [(2,2), (8,8)]
        assert {v for _, v, _ in result['words']} == {0, 1}
    checks = []
    cases = tuple(fixtures())
    for start in range(0, len(cases), 6):
        batch = cases[start:start+6]
        print(f'Signed dispatcher requests {start+1}-{start+len(batch)} of {len(cases)}', flush=True)
        expected = [prepare(*case[1:]) for case in batch]
        path = work/'SignedDispatchFixture.lean'
        calls = [row[0] for row in expected]
        if any(len(call) > 750 for call in calls):
            seen = [probes(lean, path, [call])[0] for call in calls]
        else:
            seen = bounded_probes(lean, path, calls)
        for case, (_, want, projected), got in zip(batch, expected, seen, strict=True):
            assert got == want, (case, got, want)
            checks.append(dict(name=case[0], kind=case[1].kind, threshold=case[1].threshold,
                                width_three=case[-1], branch=got['branch'], size=got['size'],
                                projected=projected, count=len(got['words'])))
    return dict(graph_requests=len(checks), complete_target_inventories=len(checks),
                encode_decode=sum(c['count'] for c in checks if not c['projected']),
                model_projections=sum(c['count'] for c in checks if c['projected']),
                compact_core_round_trips=sum(len(x['words']) for x in compact),
                branches=sorted({c['branch'] for c in checks}), checks=checks)


def audit_sources():
    here = Path(__file__).resolve().parent
    inputs = [Path(__file__).resolve(), *(here/name for name in (
        'verify_fallback_cnf.py', 'verify_cycle_search.py', 'verify_tight_cnf.py',
        'check_tight_cover.py', 'cover_probe.py', 'verify_slack_cnf.py',
    ))]
    inputs.extend(ROOT/name for name in (
        'graphs.py', 'model.py', 'circuits.py', 'solvers.py', 'classic.py',
        'encodings/deletion_cnf.py', 'encodings/cardinality.py', 'encodings/logic.py',
        'encodings/functional.py', 'encodings/binary_domains.py', 'families/deletions.py',
        'families/deletion_views.py', 'families/cover_tables.py', 'families/independent_sets.py',
        'transforms/deletions.py', 'tests/test_deletion_native.py',
    ))
    return inputs


def main():
    verify((), ('DeletionCoverSlots', 'DeletionSignedCNF', 'DeletionSignedCoverInputs',
                'DeletionSignedForestInput'), audit_sources(), replay,
           'graph-deletion-signed-dispatch-lean.json')


if __name__ == '__main__':
    main()
