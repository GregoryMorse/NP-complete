"""Replay Python's protected-cover selector on packed clique blocks."""

import json
from collections import Counter
from itertools import combinations
from pathlib import Path
from types import SimpleNamespace

from np.families.deletion_views import CoverView, _protected_cover, checked_clique_partition

from .lean_replay import ROOT, verify


FIXTURE = r'''
import DeletionCoverWidthMinimum
import Lean.Data.Json

open NPFormal
open DeletionFan (Fan)

abbrev WeightedEdge (n : Nat) := (Fin n × Fin n) × Nat

def differentEnds {n : Nat} (e : WeightedEdge n) : Bool := decide (e.1.1 ≠ e.1.2)

def fan {n : Nat} (data : List (WeightedEdge n)) (legal : data.all differentEnds = true) : Fan n where
  edges := data.map Prod.fst
  width i := (data.get ⟨i.val, by simpa using i.isLt⟩).2
  loopless := by
    intro edge found
    obtain ⟨pair,member,same⟩ := List.mem_map.mp found
    rw [← same]
    exact of_decide_eq_true (List.all_eq_true.mp legal pair member)

def packedGuardFixture {n : Nat} (data : List (WeightedEdge n)) (budget : Nat) : Bool :=
  if legal : data.all differentEnds = true then
    DeletionBitmapCoverGuard.check (fan data legal) budget
  else false

def guardReplay (n : Nat) : Lean.Json :=
  let vs := List.finRange n
  let pairs := (vs.flatMap fun a => vs.map fun b => (a,b)).filter (fun (a,b) => decide (a<b))
  Lean.toJson ((List.range (4^pairs.length)).flatMap fun code =>
    let data := pairs.zipIdx.filterMap fun (e,i) =>
      let state := (code / 4^i) % 4
      if state = 0 then none else some (e,state-1)
    (List.range (n+2)).map (packedGuardFixture data))

def minimumReplay {n : Nat} (data : List (WeightedEdge n)) (budget : Nat) : Lean.Json :=
  if legal : data.all differentEnds = true then
    let result := DeletionCoverWidthMinimum.cheapest (fan data legal) budget
    Lean.Json.arr #[Lean.toJson ((List.finRange result.edges.length).map result.width),
      Lean.toJson (DeletionBitmapCoverGuard.check result budget)]
  else Lean.Json.null
'''


def probe(lean, work, expressions):
    path = work / 'BitmapCoverGuardReplay.lean'
    path.write_text(FIXTURE + '\ndef main : IO Unit := do\n' +
                    ''.join(f'  IO.println ({call}).compress\n' for call in expressions), encoding='utf-8')
    return [json.loads(row) for row in lean('--run', path.name, timeout=180).splitlines()]


def expected(n, bundles, budget):
    if not bundles:
        return False, 'empty_base'
    source = SimpleNamespace(slots=n, threshold=budget)
    original = tuple(range(n))
    accepted = _protected_cover(source, original, bundles) is not None
    width = min(bundles.values())
    if width == 0:
        return accepted, 'zero_width'
    if budget < width:
        return accepted, 'width_exceeds_budget'
    view = CoverView(n, original, tuple(bundles))
    blocks, _ = checked_clique_partition(view.conflicts)
    lower = n-len(blocks)
    if lower < budget:
        return accepted, 'above_floor'
    if budget < lower:
        return accepted, 'below_floor'
    if width > 1:
        return accepted, 'multiple_copies_at_floor'
    return accepted, 'protected_tie' if accepted else 'unprotected_tie'


def fixture_bundles(n):
    pairs = tuple(combinations(range(n), 2))
    for code in range(4**len(pairs)):
        yield {pair: state-1 for i, pair in enumerate(pairs)
               if (state := (code >> (2*i)) & 3)}


def least_widths(n, bundles, budget):
    view = CoverView(n, tuple(range(n)), tuple(bundles))
    conflicts = view.conflicts
    groups, blocks = checked_clique_partition(conflicts)
    lower = n-len(groups)
    if lower < budget:
        return [budget+1]*len(bundles)
    if budget < lower or budget == 0:
        return [1]*len(bundles)
    result = []
    for a, b in bundles:
        neighbors = conflicts[a] | conflicts[b]
        protected = any(group != blocks[a] and group & ~neighbors == 0 for group in groups)
        result.append(2 if blocks[a] == blocks[b] and not protected else 1)
    return result


def edge_tape(bundles):
    return '[' + ','.join(f'(({a},{b}),{width})' for (a, b), width in bundles.items()) + ']'


def replay(lean, work):
    branches = Counter()
    accepted = width_checks = 0
    for n in range(5):
        print(f'Protected-cover guards on order {n}', flush=True)
        got, = probe(lean, work, [f'guardReplay {n}'])
        cases = ((bundles, budget) for bundles in fixture_bundles(n) for budget in range(n+2))
        for observed, (bundles, budget) in zip(got, cases, strict=True):
            want, branch = expected(n, bundles, budget)
            assert observed is want, (n, bundles, budget, observed, want)
            if bundles:
                minimum = least_widths(n, bundles, budget)
                assert want == all(actual >= needed for actual, needed in
                                   zip(bundles.values(), minimum, strict=True))
                width_checks += 1
            branches[branch] += 1
            accepted += want
    assert set(branches) == {
        'empty_base', 'zero_width', 'width_exceeds_budget', 'above_floor', 'below_floor',
        'multiple_copies_at_floor', 'protected_tie', 'unprotected_tie',
    }
    large = 1 << 127
    cases = [(70, {(0, 1): 1, (0, 69): 1}, budget) for budget in (0, 1, 2)]
    cases.extend((3, {(0, 1): large, (0, 2): large}, budget)
                 for budget in (large-1, large, large+1))
    calls = [f'Lean.toJson (packedGuardFixture (n:={n}) {edge_tape(bundles)} {budget})'
             for n, bundles, budget in cases]
    for observed, (n, bundles, budget) in zip(probe(lean, work, calls), cases, strict=True):
        want, _ = expected(n, bundles, budget)
        assert observed is want, (n, bundles, budget, observed, want)
    minima = cases + [
        (3, {(0, 1): 1, (0, 2): 1, (1, 2): 1}, 2),
        (4, {(0, 1): 1, (0, 2): 1, (2, 3): 1}, 2),
    ]
    calls = [f'minimumReplay (n:={n}) {edge_tape(bundles)} {budget}'
             for n, bundles, budget in minima]
    for observed, (n, bundles, budget) in zip(probe(lean, work, calls), minima, strict=True):
        minimum = least_widths(n, bundles, budget)
        assert observed == [minimum, True], (n, bundles, budget, observed, minimum)
        weighted = dict(zip(bundles, minimum, strict=True))
        assert expected(n, weighted, budget)[0]
        for pair in weighted:
            smaller = dict(weighted)
            smaller[pair] -= 1
            assert not expected(n, smaller, budget)[0], (n, smaller, budget)
    return dict(graph_budget_cases=sum(branches.values()),
                accepted=accepted, branches=dict(sorted(branches.items())), wide_cases=len(cases),
                width_checks=width_checks, attained_minima=len(minima))


def main():
    verify((), ('DeletionBitmapProtection', 'DeletionBitmapCoverGuard', 'DeletionCoverWidthMinimum'),
           [Path(__file__).resolve(), ROOT/'families/deletion_views.py',
            ROOT/'families/independent_sets.py'],
           replay, 'graph-deletion-bitmap-cover-guard-lean.json')


if __name__ == '__main__':
    main()
