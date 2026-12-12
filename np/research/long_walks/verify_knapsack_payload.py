"""Replay the complete payload exclusion and both optimal Knapsack layouts."""

import json
from itertools import product

from np.families.walks import LongestWalk
from np.lab import oracle_models
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor, decode_with_tag, encode_with_tag, recover_count
from np.research.lean_checked_replay import checked_build

from . import complete_rank, knapsack_payload
from .verify_complete_rank import HERE, LOCAL, ROOT, canonical_words, graph, packet
from .verify_knapsack_factor import RECEIPT as BASE


RECEIPT = 'results/complete-walk-knapsack-payload-lean.json'
NAMESPACE = 'AuditedWalkKnapsackPayload'
DECLARATIONS = tuple('NPFormal.' + name for name in (
    'KnapsackOneBit.profile_total', 'KnapsackOneBit.capacity_count', 'KnapsackOneBit.truth_count',
    'KnapsackOneBit.of_instance', 'WalkKnapsackPayload.census_complete', 'WalkKnapsackPayload.exactCensus',
    'WalkKnapsackPayload.strictCensus', 'WalkKnapsackPayload.oneBit_floor', 'WalkKnapsackPayload.exact_items',
    'WalkKnapsackPayload.strict_items', 'WalkKnapsackPayload.exact_oneBit_items',
    'WalkKnapsackPayload.strict_oneBit_items', 'WalkKnapsackPayload.exact_minimum',
    'WalkKnapsackPayload.strict_minimum', 'WalkKnapsackPayload.models_of_equiv',
    'KnapsackDisjoint.models', 'KnapsackDisjoint.maskCode', 'KnapsackDisjoint.rank',
    'CompleteWalkKnapsackPayload.pathExact', 'CompleteWalkKnapsackPayload.cycleExact',
    'CompleteWalkKnapsackPayload.pathStrict', 'CompleteWalkKnapsackPayload.cycleStrict',
    'CompleteWalkKnapsackPayload.pathDecision', 'CompleteWalkKnapsackPayload.cycleDecision',
    'CompleteWalkKnapsackPayload.count_exact', 'CompleteWalkKnapsackPayload.count_strict',
    'CompleteWalkKnapsackPayload.exact_vector', 'CompleteWalkKnapsackPayload.strict_vector',
    'CompleteWalkKnapsackPayload.oneBit_vector', 'CompleteWalkKnapsackPayload.strict_oneBit_vector',
    'CompleteWalkKnapsackPayload.decision_vector',
))
SAMPLES = (0, 3, 4, 7, 8, 59, 60, 503, 504, 1259, 1260, 2518, 2519)
PROGRAM = '''
import CompleteRankProbes
import CompleteWalkKnapsackPayload
set_option autoImplicit false

namespace AuditedWalkKnapsackPayload
open Lean NPFormal
open NumericRouteProbes (knapsack)
open CompleteWalkKnapsackPayload (pathProblem cycleProblem)

def census (n : Nat) : IO Unit := do
  let rows := (List.range (n+1)).flatMap fun z =>
    (List.range (n-z+1)).flatMap fun a =>
      (List.range (n-z-a+1)).map fun b =>
        let s : KnapsackOneBit.Profile := ⟨z,a,b,n-z-a-b⟩
        [KnapsackOneBit.modelCount s false false,KnapsackOneBit.modelCount s false true,
         KnapsackOneBit.modelCount s true false,KnapsackOneBit.modelCount s true true]
  IO.println (toJson rows).compress

def row {P : Problem} (p : P.Instance) (numbers : List Nat)
    (rank : WitnessEquiv (Solutions P p) (Fin 2520)) (render : Solutions P p → Json)
    (exact : ParsimoniousReduction P NumericILP.knapsackProblem)
    (strict : UniformReduction P NumericILP.knapsackProblem)
    (decision : DecisionReduction P NumericILP.knapsackProblem) : IO Unit := do
  let words := numbers.filterMap fun i => if h : i<2520 then some (rank.decode ⟨i,h⟩) else none
  let yes := exact.map p
  let tagged := strict.map p
  let empty := decision.map p
  IO.println (Json.mkObj [
    ("decision",knapsack.data empty),("decisionVector",toJson (RankKnapsack.vector empty)),
    ("exact",CompleteRankProbes.exactRows p exact knapsack words render),
    ("strict",CompleteRankProbes.taggedRows p strict knapsack words render),
    ("exactVector",toJson (RankKnapsack.vector yes)),("strictVector",toJson (RankKnapsack.vector tagged))
  ]).compress

def path (oneBit : Bool) (samples : List Nat) : IO Unit := do
  let p : pathProblem.Instance := CompleteRankProbes.graph 7
  row p samples (CompleteWalkKnapsackPayload.pathRank p) (WalkCNFProbes.code ∘ Subtype.val)
    (CompleteWalkKnapsackPayload.pathExact oneBit) (CompleteWalkKnapsackPayload.pathStrict oneBit)
    CompleteWalkKnapsackPayload.pathDecision

def cycle (oneBit : Bool) (samples : List Nat) : IO Unit := do
  let p : cycleProblem.Instance := CompleteRankProbes.graph 8
  row p samples (CompleteWalkKnapsackPayload.cycleRank p) (WalkCNFProbes.code ∘ Subtype.val)
    (CompleteWalkKnapsackPayload.cycleExact oneBit) (CompleteWalkKnapsackPayload.cycleStrict oneBit)
    CompleteWalkKnapsackPayload.cycleDecision

end AuditedWalkKnapsackPayload
'''


def census(n):
    """Count masks by dynamic programming on the two one-bit inequalities."""
    for z in range(n + 1):
        for a in range(n - z + 1):
            for b in range(n - z - a + 1):
                counts = {(0, 0): 1 << z}
                items = [(0, 1)] * a + [(1, 0)] * b + [(1, 1)] * (n - z - a - b)
                for weight, profit in items:
                    updated = counts.copy()
                    for (w, p), count in counts.items():
                        if w + weight <= 1:
                            state = (w + weight, min(1, p + profit))
                            updated[state] = updated.get(state, 0) + count
                    counts = updated
                yield [sum(v for (w, p), v in counts.items() if w <= c and p >= g)
                       for c, g in product(range(2), repeat=2)]


def vector(target):
    return [target.parameters[k] for k in ('n', 'b_w', 'b_p', 'b_W', 'b_P', 'integer_payload_bits')]


def fixtures():
    for p in (LongestWalk(graph(7), 7), LongestWalk(graph(8), 8, 'longest-cycle')):
        for layout in knapsack_payload.LAYOUTS:
            yield p, layout


def check_walk(p, layout, observed):
    words = set(canonical_words(p))
    assert len(words) == 2520 and all(p.accepts(w) for w in words)
    decision = knapsack_payload.build(p, layout=layout, contract='decision')
    exact = knapsack_payload.build(p, layout=layout)
    strict = knapsack_payload.build(p, layout=layout, contract='strict_division')
    assert count_factor(exact) == 1 and count_factor(strict) == 2
    assert (decision.counting, tuple(oracle_models(decision.target))) == ('decision_only', ((),))
    assert p.accepts(decision.decode(()))
    expected = ([12, 1, 1, 2, 1, 27], [13, 1, 1, 2, 1, 29]) if layout == 'payload' else (
        [13, 1, 1, 1, 1, 28], [14, 1, 1, 1, 1, 30])
    assert observed['decision'] == packet(decision.target)
    assert observed['decisionVector'] == vector(decision.target) == [0, 1, 1, 1, 1, 2]
    assert (observed['exactVector'], observed['strictVector']) == (vector(exact.target), vector(strict.target)) == expected

    for key, reduction in (('exact', exact), ('strict', strict)):
        factor = count_factor(reduction)
        row = observed[key]
        assert row['target'] == packet(reduction.target)
        if factor == 2:
            assert row['factor'] == factor
        target = set(oracle_models(reduction.target))
        assert len(target) == len(words) * factor
        assert recover_count(reduction, len(target)) == len(words)
        if factor == 2:
            assert len(target) > len(words)
        pairs = {(w, tag) for w in words for tag in range(factor)}
        assert {encode_with_tag(reduction, w, tag) for w, tag in pairs} == target
        assert {decode_with_tag(reduction, word) for word in target} == pairs
        lean_pairs = []
        for i in SAMPLES:
            w = complete_rank._unrank(p, i)
            for tag in range(factor):
                image = list(encode_with_tag(reduction, w, tag))
                lean_pairs.append([list(w), image, list(w)] if factor == 1 else [list(w), tag, image, list(w), tag])
        assert row['pairs'] == lean_pairs


def main():
    memory = limit_memory(1450)
    inputs = ('research/long_walks/knapsack_payload.py', 'research/long_walks/verify_knapsack_payload.py')
    prefix = f'import {NAMESPACE}\nopen {NAMESPACE}'
    profiles = list(fixtures())
    with checked_build(ROOT, modules=('CompleteRankProbes', 'CompleteWalkKnapsackPayload'),
                       inputs=inputs, receipts=(BASE,),
                       local_roots=(HERE, ROOT/'research/mixed_radix',
                                    *(ROOT/'research'/p for p in (*LOCAL, 'exact_cover_columns/formal'))),
                       namespace=NAMESPACE, generated=PROGRAM, declarations=DECLARATIONS) as (replay, metadata):
        one_bit_targets = 0
        for n, observed in zip((12, 13), replay(prefix, ['  census 12', '  census 13'], 2), strict=True):
            checked = list(census(n))
            blocked = {2520} if n == 12 else {5040, 7560}
            assert observed == checked
            assert all(not blocked.intersection(counts) for counts in checked)
            one_bit_targets += 4 * len(checked)
        calls = [f"  {'cycle' if p.cyclic else 'path'} {str(layout == 'one_bit').lower()} {list(SAMPLES)}"
                 for p, layout in profiles]
        for (p, layout), row in zip(profiles, replay(prefix, calls, 4), strict=True):
            check_walk(p, layout, row)
    report = dict(successful=True, scope='Every Knapsack target with count 2520, or a strict positive '
                  'integer multiple, under positive unsigned field widths. Decision, exact and strict '
                  'payload minima and the least item counts with all fields one bit wide.',
                  source_layout_profiles=len(profiles), one_bit_targets=one_bit_targets,
                  complete_counted_target_inventories=2*len(profiles), lean_pairs=3*len(SAMPLES)*len(profiles),
                  true_decision_payload_bits=2, exact_payload_bits=27, strict_payload_bits=29,
                  one_bit_minimum_items=dict(exact=13, strict=14),
                  memory=memory, peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT/RECEIPT).write_text(json.dumps(report, indent=2, sort_keys=True)+'\n', encoding='utf-8')
    print(f'{one_bit_targets} one-bit targets and {2*len(profiles)} complete counted inventories checked.', flush=True)


if __name__ == '__main__':
    main()
