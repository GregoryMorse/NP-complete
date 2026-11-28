"""Check direct and folded unary budget clauses against their Python emitters."""

from itertools import combinations
import json
from math import comb
from pathlib import Path

from np.circuits import CircuitCNF
from np.encodings.cardinality import choose, direct, unary
from np.encodings.deletion_cnf import cycle_clauses
from np.encodings.deletion_layout import emit_cover_layout
from np.encodings.logic import Logic
from np.families.deletion_views import cover_view
from np.families.deletions import GraphDeletion
from np.families.independent_sets import clique_partition
from np.graphs import Graph
from np.transforms.deletions import deletion_to_cnf

from .check_tight_cover import target_census
from .lean_replay import ROOT, verify
from .verify_tight_cnf import code, sat_words


FIXTURE = r'''
import DeletionDirectOptimal
import DeletionBudgetAttach
import Lean.Data.Json
open NPFormal NPFormal.TightCoverBudget

def signed {n : Nat} (l : Literal n) : Int :=
  let id : Int := l.index.val+1
  if l.positive then id else -id

def tape (f : CNF) : List (List Int) :=
  [[Int.ofNat f.n,Int.ofNat (TightCoverCNF.width f)]] ++ f.clauses.map (List.map signed)

def pack {n : Nat} (w : Fin n → Bool) : Nat :=
  ((List.finRange n).map (fun i => if w i then 2^i.val else 0)).sum

def census (n k : Nat) (f : CNF)
    (e : WitnessEquiv {w // selectedCount (n:=n) w≤k} (Solutions satProblem f)) :
    List (List Int) :=
  (List.range (2^n)).filterMap fun u =>
    let w := fun i : Fin n => u.testBit i.val
    if ok : selectedCount w≤k then
      let out := e.encode ⟨w,ok⟩
      some [Int.ofNat u,Int.ofNat (pack out.val),Int.ofNat (pack (e.decode out).val)]
    else none

def directCase (n k : Nat) : List (List (List Int)) :=
  let src := DeletionDirectBudget.output n k
  let e := DeletionDirectBudget.witnesses n k
  let narrowed := TypedCNF.exactPrefix.map src
  let narrowCodec := e.trans (TypedCNF.exactPrefix.witnesses src)
  -- The width-three solution type has the same declared witnesses and predicate.
  [tape src,tape narrowed.val,census n k src e,census n k narrowed.val narrowCodec]

def unaryCase (n k : Nat) : List (List (List Int)) :=
  let f := DeletionUnaryBudget.output n k
  [tape f,census n k f (DeletionUnaryBudget.witnesses n k)]

def withCensus {n : Nat} (g : DeletionBudgetAttach.Groups n) (k : Nat) (f : CNF)
    (e : WitnessEquiv (DeletionBudgetAttach.exposed g k) (Solutions satProblem f)) :
    List (List Int) :=
  (List.range (2^n)).filterMap fun (u : Nat) =>
    let w := fun i : Fin n => u.testBit i.val
    if ok : selectedCount w≤k ∧ g.all (fun row => row.any w)=true then
      let out := e.encode ⟨w,ok.1,List.all_eq_true.mp ok.2⟩
      some [Int.ofNat u,Int.ofNat (pack out.val),Int.ofNat (pack (e.decode out).val)]
    else none

def withOutput {n : Nat} (g : DeletionBudgetAttach.Groups n) (k : Nat) (f : CNF)
    (e : WitnessEquiv (DeletionBudgetAttach.exposed g k) (Solutions satProblem f)) :
    List (List (List Int)) :=
  let target := TypedCNF.exactPrefix.map f
  [tape f,tape target.val,withCensus g k f e,withCensus g k target.val (DeletionBudgetAttach.narrowed e)]

def attachedCase (n k : Nat) (g : DeletionBudgetAttach.Groups n) : List (List (List Int)) :=
  withOutput g k (DeletionBudgetAttach.direct g k) (DeletionBudgetAttach.directWitnesses g k) ++
  withOutput g k (DeletionBudgetAttach.unary g k) (DeletionBudgetAttach.unaryWitnesses g k)
'''


def python_circuit(name, n, k, narrow):
    literals = tuple(range(1, n+1))
    c = CircuitCNF(n, constant=name == 'unary', width_three=narrow)
    if name == 'unary':
        unary(Logic(c), literals, k)
    else:
        # The no-logic branch writes these same rows straight to CircuitCNF.
        direct(c, literals, k)
    return c


def compare(name, n, k, narrow, tape, rows, extra=()):
    circuit = python_circuit(name, n, k, narrow)
    budget_gates = tuple(gate for _, gate, _ in circuit.gates)
    for row in extra:
        circuit.clause(tuple(i+1 for i in row))
    out = circuit.finish()
    assert tape == [[out.nvars, out.parameters['k']], *map(list, out.clauses)], (name, n, k, narrow)
    expected = {u for u in range(1 << n) if u.bit_count() <= k
                and all(any(u & (1 << i) for i in ob) for ob in extra)}
    assert {u for u, _, _ in rows} == expected and len(rows) == len(expected)
    seen = set()
    for u in range(1 << n):
        bits = tuple(bool(u & (1 << i)) for i in range(n))
        extension = circuit.evaluate(bits)
        assert out.accepts(extension) == (u in expected), (name, n, k, u)
    for u, model, restored in rows:
        bits = tuple(bool(u & (1 << i)) for i in range(n))
        assert code(circuit.evaluate(bits)) == model and restored == u
        seen.add(model)
    assert len(rows) == len(seen)
    complete = out.nvars <= 12
    if complete:
        assert sat_words(out.nvars, out.clauses) == seen, (name, n, k, narrow)
    actual = tuple(out.parameters[key] for key in ('n', 'm', 'L', 'k'))
    if name == 'direct':
        count = comb(n, k+1)
        splits = count*max(k-2, 0) if narrow else 0
        width = min(3, k+1) if narrow else k+1
        formula = (n+splits, count+3*splits, (k+1)*count+6*splits, width if count else 0)
        if not extra:
            assert len(rows) == sum(comb(n, i) for i in range(min(k, n)+1))
    else:
        ands = sum(min(k-1, j) for j in range(1, n-1)) if k else 0
        ors = sum(min(k, j) for j in range(1, n-1))
        guards = max(n-k, 0)
        gates = ands+ors
        occurrences = guards if not k else 2*guards
        width = 3 if gates else (2 if k and guards else 1)
        formula = (n+1+gates, 1+3*gates+guards, 1+7*gates+occurrences, width)
        assert budget_gates.count('and') == ands
        assert budget_gates.count('or') == ors
    v, m, literals, width = formula
    splits = sum(max(0, len(row)-3) for row in extra) if narrow else 0
    row_width = max(map(len, extra), default=0)
    formula = (v+splits, m+len(extra)+3*splits, literals+sum(map(len, extra))+6*splits,
               max(width, min(row_width, 3) if narrow else row_width))
    assert actual == formula, (name, n, k, narrow, actual, formula)
    if name == 'direct' and not extra and not narrow:
        assert out.clauses == tuple(tuple(-i for i in group) for group in combinations(range(1, n+1), k+1))
    return dict(mode=name, n=n, bound=k, width_three=narrow, parameters=actual,
                round_trips=len(rows), complete_target=complete)


def attachment_cases():
    def cycle(n, directed, kind, budget):
        return GraphDeletion(Graph(n, tuple((i, (i+1) % n) for i in range(n)), directed), budget, kind)

    edge = ((0, 1),)
    slack_fan = Graph(5, edge + tuple((a, v) for a in (0, 1) for v in (2, 3, 4)), False)
    yield 'slack_fan', GraphDeletion(slack_fan, 2, 'feedback-vertex-set')
    yield 'slack_bidirected', emit_cover_layout(
        Graph(4, edge, False), 2, 'directed-feedback-vertex-set', ()
    ).target
    yield 'forest_cycle', cycle(4, False, 'feedback-vertex-set', 1)
    yield 'directed_v_cycle', cycle(4, True, 'directed-feedback-vertex-set', 2)
    yield 'directed_a_cycle', cycle(4, True, 'directed-feedback-arc-set', 1)
    yield 'odd_cycle', cycle(5, False, 'odd-cycle-transversal', 1)


def positive_rows(target):
    view = cover_view(target)
    if view is None:
        result = cycle_clauses(target.graph, target.kind)
        assert result
        return result
    partition = clique_partition(view.conflicts, (1 << len(view.original))-1)
    assert len(view.original)-len(partition) < target.threshold
    return tuple(tuple(view.original[v] for v in edge) for edge in view.edges)


def compare_attached(name, source, obligations, observed):
    result = []
    raw = target_census(source, independent=True)
    n, k = source.slots, source.threshold
    for i, mode in enumerate(('direct', 'unary')):
        flat, narrow, flat_words, narrow_words = observed[4*i:4*i+4]
        for narrowed, tape, words in ((False, flat, flat_words), (True, narrow, narrow_words)):
            assert choose(n, k, narrowed, mode) == mode
            row = compare(mode, n, k, narrowed, tape, words, obligations)
            row['fixture'] = name
            red = deletion_to_cnf(source, width_three=narrowed, cardinality_encoding=mode, graph_encoding='cycles')
            assert red.counting == 'bijective'
            assert tape == [[red.target.nvars, red.target.parameters['k']], *map(list, red.target.clauses)], name
            expected = {original: encoded for original, encoded, _ in words}
            assert expected == {code(w): code(red.encode(w)) for w in raw}, name
            assert all(red.decode(red.encode(w)) == w for w in raw), name
            result.append(row)
    return result


def replay(lean, work):
    cases = [(name, n, k) for name in ('direct', 'unary') for n in range(9) for k in range(n+2)]
    attach = [(name, source, positive_rows(source)) for name, source in attachment_cases()]
    calls = [f'{name}Case {n} {k}' for name, n, k in cases]
    calls.extend(f'attachedCase {source.slots} {source.threshold} {list(map(list, obligations))}'
                 for _, source, obligations in attach)
    source = work / 'BudgetFixture.lean'
    source.write_text(FIXTURE + '\ndef main : IO Unit := do\n' +
                      ''.join(f'  IO.println (Lean.toJson ({call})).compress\n' for call in calls),
                      encoding='utf-8')
    checks = []
    arrays = list(map(json.loads, lean('--run', source.name).splitlines()))
    for (name, n, k), observed in zip(cases, arrays[:len(cases)], strict=True):
        if name == 'unary':
            tape, rows = observed
            checks.extend(compare(name, n, k, narrow, tape, rows) for narrow in (False, True))
        else:
            flat, narrowed, raw_words, narrow_words = observed
            checks.append(compare(name, n, k, False, flat, raw_words))
            checks.append(compare(name, n, k, True, narrowed, narrow_words))
    for (name, instance, rows), observed in zip(attach, arrays[len(cases):], strict=True):
        checks.extend(compare_attached(name, instance, rows, observed))
    return dict(profiles=len(checks), round_trips=sum(c['round_trips'] for c in checks),
                raw_graph_fixtures=len(attach),
                complete_target_censuses=sum(c['complete_target'] for c in checks), checks=checks)


def main():
    here = Path(__file__).resolve().parent
    selected = ('DeletionDirectBudget', 'DeletionDirectOptimal', 'DeletionLogic', 'DeletionUnaryBudget',
                'DeletionBudgetAttach')
    inputs = [Path(__file__).resolve(), here / 'verify_tight_cnf.py', here / 'check_tight_cover.py']
    inputs.extend(ROOT / name for name in (
        'model.py', 'circuits.py', 'encodings/cardinality.py', 'encodings/logic.py',
        'encodings/deletion_cnf.py', 'transforms/deletions.py', 'encodings/deletion_layout.py',
        'graphs.py', 'families/deletion_views.py', 'families/deletions.py', 'families/independent_sets.py',
    ))
    verify(('TightCoverBudget', 'DeletionCliqueBudget', 'TightCoverCNF'), selected, inputs, replay,
           'graph-deletion-budget-lean.json')


if __name__ == '__main__':
    main()
