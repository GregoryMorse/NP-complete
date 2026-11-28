"""Replay the balanced binary count circuit and its final comparison."""

from collections import Counter
import json
from pathlib import Path

from np.circuits import CircuitCNF
from np.encodings.binary_domains import upper_bound_clauses
from np.encodings.cardinality import binary
from np.encodings.logic import Logic
from np.transforms.deletions import deletion_to_cnf

from .check_tight_cover import target_census
from .lean_replay import ROOT, verify
from .verify_budget_cnf import attachment_cases, positive_rows
from .verify_tight_cnf import code, sat_words


FIXTURE = r'''
import DeletionBinaryBudget
import DeletionComparatorOptimum
import Lean.Data.Json
open NPFormal NPFormal.TightCoverBudget

def signed {n : Nat} (l : Literal n) : Int :=
  if l.positive then Int.ofNat (l.index.val+1) else -Int.ofNat (l.index.val+1)

def tape (f : CNF) : List (List Int) :=
  [[Int.ofNat f.n,Int.ofNat (TightCoverCNF.width f)]] ++ f.clauses.map (List.map signed)

def pack {n : Nat} (w : Fin n → Bool) : Nat :=
  ((List.finRange n).map (fun i => if w i then 2^i.val else 0)).sum

def census {n : Nat} (g : DeletionBudgetAttach.Groups n) (k : Nat) (f : CNF)
    (e : WitnessEquiv (DeletionBudgetAttach.exposed g k) (Solutions satProblem f)) :
    List (List Int) :=
  (List.range (2^n)).filterMap fun (u : Nat) =>
    let w := fun i : Fin n => u.testBit i.val
    if ok : selectedCount w≤k ∧ g.all (fun row => row.any w)=true then
      let a := e.encode ⟨w,ok.1,List.all_eq_true.mp ok.2⟩
      some [Int.ofNat u,Int.ofNat (pack a.val),Int.ofNat (pack (e.decode a).val)]
    else none

def report (n k : Nat) (g : DeletionBudgetAttach.Groups n) (small : Bool) :
    List (List (List Int)) :=
  if bound : k≤n then
    let f := DeletionBinaryBudget.attached g k
    let t := TypedCNF.exactPrefix.map f
    let e := DeletionBinaryBudget.attachedWitnesses g k bound
    let ct := DeletionBinaryTree.compile n
    let word := ct.out.bits.map DeletionLogic.intId
    let flat := if small then census g k f e else []
    let narrowed := if small && f.clauses.any (fun row => 3<row.length) then
      census g k t.val (DeletionBudgetAttach.narrowed e) else flat
    [tape f,tape t.val,[word],flat,narrowed]
  else []

def comparator (n k : Nat) : List (List Int) :=
  (UnsignedBoundClauses.bounded n k).map fun row =>
    row.map DeletionLogic.intId
'''


def tree_shape(n):
    """Accumulate gate counts once per adjacent merge, using only subtree sizes."""
    masses = [1] * n
    ands = ors = xors = 0
    while len(masses) > 1:
        merged = []
        for a, b in zip(masses[::2], masses[1::2]):
            u, v = sorted((a.bit_length(), b.bit_length()))
            width = (a+b).bit_length()
            ands += u + min(v, width-1) - 1
            ors += u - 1
            xors += u + v - 1
            merged.append(a+b)
        if len(masses) % 2:
            merged.append(masses[-1])
        masses = merged
    return ands, ors, xors


def comparator_widths(n, k):
    return [1+(k>>(j+1)).bit_count() for j in range(n.bit_length()) if not k & (1 << j)]


def emitter(n, k, rows, narrow):
    c = CircuitCNF(n, constant=True, width_three=narrow)
    binary(Logic(c), tuple(range(1, n+1)), k)
    for row in rows:
        c.clause(tuple(i+1 for i in row))
    return c


def compares(n, k, rows, expected_tape, root_word, words, narrow, small):
    c = emitter(n, k, rows, narrow)
    target = c.finish()
    assert expected_tape == [[target.nvars, target.parameters['k']], *map(list, target.clauses)], (n, k, narrow)
    a, o, x = tree_shape(n)
    comparator = comparator_widths(n, k)
    widths = comparator + list(map(len, rows))
    splits = sum(max(0, d-3) for d in widths) if narrow else 0
    assert Counter(gate for _, gate, _ in c.gates) == Counter({'and': a, 'or': o+splits, 'xor': x})
    assert len(root_word) == n.bit_length() and len(set(root_word)) == len(root_word)
    assert all(1 <= v <= n+1+a+o+x and v != n+1 for v in root_word)
    if not narrow:
        assert [len(row) for row in expected_tape[2+3*(a+o)+4*x:]] == widths
    max_width = max([3 if a+o+x else 1, *widths])
    if narrow:
        max_width = min(3, max_width)
    expected_size = (n+1+a+o+x+splits, 1+3*(a+o)+4*x+len(widths)+3*splits,
                     1+7*(a+o)+12*x+sum(widths)+6*splits, max_width)
    assert tuple(target.parameters[key] for key in ('n', 'm', 'L', 'k')) == expected_size

    if small:
        probes = range(1 << n)
    else:
        probes = {0, (1 << k)-1, (1 << min(k+1, n))-1, (1 << n)-1, (1 << (n-1))}
    found = {}
    for u in probes:
        w = tuple(bool(u & (1 << i)) for i in range(n))
        model = c.evaluate(w)
        total = sum(1 << i for i, v in enumerate(root_word) if model[v-1])
        assert total == u.bit_count(), (n, k, u, total)
        good = total <= k and all(any(w[i] for i in row) for row in rows)
        assert target.accepts(model) == good, (n, k, u)
        if good:
            found[u] = code(model)
    complete = small and target.nvars <= 12
    if small:
        assert found == {u: v for u, v, _ in words}
        assert len(words) == len(found) and all(u == restored for u, _, restored in words)
    else:
        assert not words
    if complete:
        assert sat_words(target.nvars, target.clauses) == set(found.values())
    return dict(n=n, bound=k, width_three=narrow, parameters=expected_size,
                round_trips=len(words), complete_target=complete)


def cases():
    for n in range(1, 9):
        for k in range(n+1):
            yield 'budget', n, k, (), True, None
    for n in (9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 100):
        for k in sorted({0, n//2, n-1, n}):
            yield 'large_budget', n, k, (), False, None
    for n, k in ((17, 14), (32, 30), (65, 62)):
        yield 'wide_comparison', n, k, (), False, None
    for name, instance in attachment_cases():
        yield name, instance.slots, instance.threshold, positive_rows(instance), True, instance


def run_cases(lean, work, calls):
    fixture = work / 'BinaryBudgetFixture.lean'
    for i in range(0, len(calls), 14):
        fixture.write_text(FIXTURE + '\ndef main : IO Unit := do\n' +
                           ''.join(f'  IO.println (Lean.toJson ({call})).compress\n' for call in calls[i:i+14]),
                           encoding='utf-8')
        yield from map(json.loads, lean('--run', fixture.name).splitlines())


def replay(lean, work):
    profiles = tuple(cases())
    calls = [f'report {n} {k} {list(map(list, rows))} {str(small).lower()}'
             for _, n, k, rows, small, _ in profiles]
    results = run_cases(lean, work, calls)
    checks = []
    for (name, n, k, rows, small, instance), observed in zip(profiles, results, strict=True):
        raw = target_census(instance, independent=True) if instance is not None else None
        flat, narrow, (root_word,), flat_words, narrow_words = observed
        for narrowed, tape, words in ((False, flat, flat_words), (True, narrow, narrow_words)):
            row = compares(n, k, rows, tape, root_word, words, narrowed, small)
            row['fixture'] = name
            if instance is not None:
                red = deletion_to_cnf(instance, width_three=narrowed, cardinality_encoding='binary',
                                      graph_encoding='cycles')
                assert red.counting == 'bijective'
                assert tape == [[red.target.nvars, red.target.parameters['k']], *map(list, red.target.clauses)], name
                assert {u: v for u, v, _ in words} == {code(w): code(red.encode(w)) for w in raw}, name
                assert all(red.decode(red.encode(w)) == w for w in raw), name
            checks.append(row)
    widths = [(n, k) for n in range(7) for k in range(1 << n)]
    rejections = 0
    for (n, k), tape in zip(widths, run_cases(lean, work, [f'comparator {n} {k}' for n, k in widths]), strict=True):
        assert tape == [list(row) for row in upper_bound_clauses(range(1, n+1), k)]
        assert sat_words(n, tape) == set(range(k+1))
        for row in tape:
            ob = sum(1 << (-v-1) for v in row)
            assert ob > k and sum(all(ob & (1 << (-v-1)) for v in c) for c in tape) == 1
            assert all((ob ^ (1 << (-v-1))) <= k for v in row)
            rejections += 1
    return dict(profiles=len(checks), large_profiles=2*sum(not small for _, _, _, _, small, _ in profiles),
                comparator_profiles=len(widths), minimal_rejections=rejections,
                raw_graph_fixtures=sum(instance is not None for _, _, _, _, _, instance in profiles),
                round_trips=sum(c['round_trips'] for c in checks),
                complete_target_censuses=sum(c['complete_target'] for c in checks), checks=checks)


def main():
    here = Path(__file__).resolve().parent
    selected = ('DeletionBinaryAdder', 'DeletionBinaryTree', 'DeletionClauseLogic', 'DeletionBinaryBudget',
                'DeletionBlockerOptimum', 'DeletionComparatorOptimum')
    dependencies = ('TightCoverBudget', 'DeletionCliqueBudget', 'TightCoverCNF', 'DeletionDirectBudget',
                    'DeletionLogic', 'DeletionUnaryBudget', 'DeletionBudgetAttach')
    inputs = [Path(__file__).resolve(), here / 'verify_budget_cnf.py', here / 'verify_tight_cnf.py',
              here / 'check_tight_cover.py']
    inputs.extend(ROOT / name for name in (
        'model.py', 'circuits.py', 'encodings/cardinality.py', 'encodings/logic.py', 'encodings/binary_domains.py',
        'encodings/deletion_cnf.py', 'transforms/deletions.py', 'encodings/deletion_layout.py', 'graphs.py',
        'families/deletion_views.py', 'families/deletions.py', 'families/independent_sets.py',
    ))
    verify(dependencies, selected, inputs, replay, 'graph-deletion-binary-budget-lean.json')


if __name__ == '__main__':
    main()
