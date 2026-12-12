"""Verify the factor-13 Knapsack payload minimum and replay both walk codecs."""

import json

from np.families.walks import LongestWalk
from np.lab import oracle_models
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor, decode_with_tag, encode_with_tag, recover_count
from np.research.lean_checked_replay import checked_build

from . import complete_rank, knapsack_factor, rank_knapsack
from .verify_complete_rank import RECEIPT as BASE
from .verify_complete_rank import HERE, LOCAL, ROOT, canonical_words, graph, packet


RECEIPT = 'results/complete-walk-knapsack-factor-lean.json'
NAMESPACE = 'AuditedWalkKnapsackFactor'
DECLARATIONS = tuple('NPFormal.RankKnapsackFactor.' + name for name in (
    'counted', 'payload_lower', 'exact_vector', 'factor13_vector', 'small_factors',
    'small_factors_unique', 'large_factors', 'factor13_minimum', 'factor13_unique', 'factor13_fixed_decoder',
))
PROGRAM = '''
import CompleteRankProbes
import RankKnapsackFactor
set_option autoImplicit false

namespace AuditedWalkKnapsackFactor
open Lean NPFormal
open NumericRouteProbes (knapsack)

def tape (factor : Nat) : IO Unit := do
  let t := RankKnapsack.emit (2520*factor)
  IO.println (Json.mkObj [("target",knapsack.data t),("vector",toJson (RankKnapsack.vector t))]).compress

def row {P : Problem} (p : P.Instance) (q : P.Instance → Nat) (positive : ∀ a,0<q a)
    (rank : ∀ a,WitnessEquiv (Solutions P a) (Fin (q a))) (render : Solutions P p → Json) : IO Unit := do
  let samples := [0,1,q p/2,q p-1].filterMap fun i =>
    if h : i<q p then some ((rank p).decode ⟨i,h⟩) else none
  let r := RankKnapsackFactor.counted q positive rank 13 (by decide)
  IO.println (CompleteRankProbes.taggedRows p r knapsack samples render).compress

def path : IO Unit := do
  let p : CompleteWalkRank.pathProblem.Instance := ⟨5,CompleteRankProbes.graph 7⟩
  row p (fun a => OrientedPermutationRank.count a.1) (fun a => OrientedPermutationRank.positive a.1)
    (fun a => CompleteWalkRank.pathRank a.2) (WalkCNFProbes.code ∘ Subtype.val)

def cycle : IO Unit := do
  let p : CompleteWalkRank.cycleProblem.Instance := ⟨5,CompleteRankProbes.graph 8⟩
  row p (fun a => OrientedPermutationRank.count a.1) (fun a => OrientedPermutationRank.positive a.1)
    (fun a => CompleteWalkRank.cycleRank a.2) (WalkCNFProbes.code ∘ Subtype.val)

end AuditedWalkKnapsackFactor
'''


def check_walk(source, observed):
    exact = rank_knapsack.build(source)
    tagged = knapsack_factor.build(source, 13)
    source_words = set(canonical_words(source))
    assert len(source_words) == 2520 and all(source.accepts(w) for w in source_words)
    assert observed['target'] == packet(tagged.target) and observed['factor'] == count_factor(tagged) == 13
    expected = []
    for rank in (0, 1, 1260, 2519):
        w = complete_rank._unrank(source, rank)
        for tag in range(13):
            image = encode_with_tag(tagged, w, tag)
            expected.append([list(w), tag, list(image), list(w), tag])
    assert observed['pairs'] == expected

    exact_words = set(oracle_models(exact.target))
    assert len(exact_words) == 2520
    assert {exact.decode(word) for word in exact_words} == source_words
    assert {exact.encode(w) for w in source_words} == exact_words
    raw_words = set(oracle_models(tagged.target))
    assert len(raw_words) == 32760 > len(exact_words)
    assert recover_count(tagged, len(raw_words)) == len(source_words)
    pairs = {(w, tag) for w in source_words for tag in range(13)}
    assert {decode_with_tag(tagged, word) for word in raw_words} == pairs
    assert {encode_with_tag(tagged, *pair) for pair in pairs} == raw_words
    return len(exact_words), len(raw_words)


def main():
    memory = limit_memory(1450)
    factors = range(1, 28)
    prefix = f'import {NAMESPACE}\nopen {NAMESPACE}'
    inputs = ('research/long_walks/knapsack_factor.py', 'research/long_walks/verify_knapsack_factor.py')
    with checked_build(ROOT, modules=('CompleteRankProbes', 'RankKnapsackFactor'), inputs=inputs, receipts=(BASE,),
                       local_roots=(HERE, ROOT/'research/mixed_radix',
                                    *(ROOT/'research'/p for p in (*LOCAL, 'exact_cover_columns/formal'))),
                       namespace=NAMESPACE, generated=PROGRAM, declarations=DECLARATIONS) as (replay, metadata):
        tapes = [f'  tape {factor}' for factor in factors]
        payloads = {}
        for factor, observed in zip(factors, replay(prefix, tapes, 27), strict=True):
            target = rank_knapsack.interval(2520*factor)
            p = target.parameters
            expected = [p[k] for k in ('n', 'b_w', 'b_p', 'b_W', 'b_P', 'integer_payload_bits')]
            assert observed == dict(target=packet(target), vector=expected)
            payloads[factor] = expected[-1]
        assert payloads[1] == 79 and payloads[13] == 35 and payloads[27] >= 36
        assert [f for f in range(2, 27) if payloads[f] <= 35] == [13]
        path, cycle = replay(prefix, ['  path', '  cycle'], 2)
        assert check_walk(LongestWalk(graph(7), 7), path) == (2520, 32760)
        assert check_walk(LongestWalk(graph(8), 8, 'longest-cycle'), cycle) == (2520, 32760)
    report = dict(successful=True, scope='Minimum integer payload over all strict factors for count 2520 '
                  'in the fixed minimum-width binary rank decoder class using capacity alone.',
                  factors_replayed=list(factors), payload_by_factor=payloads, complete_target_inventories=4,
                  exact_count=2520, tagged_count=32760, lean_pairs=104, memory=memory,
                  peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT/RECEIPT).write_text(json.dumps(report, indent=2, sort_keys=True)+'\n', encoding='utf-8')
    print('Factor 13: 35 payload bits; two exact counts 2520 and two counted targets 32760.', flush=True)


if __name__ == '__main__':
    main()
