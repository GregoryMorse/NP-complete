"""Transfer the finite eight-witness Partition payload bounds to clique partitions."""

import json

from np.lab import oracle_models
from np.optimality.memory import limit_memory, peak_memory
from np.research.lean_checked_replay import checked_build
from np.research.partition_tags.payload_certificate import STRICT_MASKS, dynamic_raw, worlds
from np.testing.zero_blocks import decode_three, encode_three
from np.transforms.numeric import sum_to_partition

from .numeric_cube import cube_reduction
from .partition_cnf_routes import lean_cases
from .verify_numeric_frontier import clique
from .verify_partition_cnf import HERE, LOCAL, RECEIPT as BINARY, ROOT


RECEIPT = 'results/clique-partition-four-payload-lean.json'
DECLARATIONS = tuple('NPFormal.PartitionFourPayload.' + name for name in (
    'sourceBits', 'normalizedExactWitnesses', 'rawExactWitnesses', 'rawStrictWitnesses',
    'normalizedStrictWitnesses', 'normalized_exact_minimum', 'raw_exact_minimum',
    'normalized_strict_minimum', 'raw_strict_minimum', 'decision_optima',
))
INPUTS = (
    'research/clique_partitions/verify_four_payload.py', 'research/clique_partitions/numeric_cube.py',
    'research/partition_tags/payload_certificate.py', 'testing/zero_blocks.py',
    'transforms/numeric.py', 'encodings/partition_forward.py', 'families/numeric.py',
)


PROBE = r'''import PartitionFourPayload
import PartitionProbes
set_option autoImplicit false
set_option warningAsError true
namespace AuditedPartitionFourPayload
open Lean NPFormal PartitionFourPayload
open CliquePartitionWords (Instance problem)

def report {Q : Problem} (p : Instance) (target : Q.Instance) (tape : PartitionSum.Instance)
    (bits : Solutions Q target → List Bool) (name : String) (d : Nat)
    (codec : WitnessEquiv (Solutions problem p × Fin d) (Solutions Q target)) : Json :=
  let view := PartitionProbes.partitionView
  let pairs := (view.models p).flatMap fun w => (List.finRange d).map fun tag =>
    let b := codec.encode (w,tag)
    let (a,t) := codec.decode b
    Json.arr #[view.word p w,toJson tag.val,toJson (bits b),view.word p a,toJson t.val]
  Json.mkObj [("policy",toJson name),("tape",toJson (List.ofFn tape.items)),
    ("size",toJson [tape.n,tape.itemBits,tape.n*tape.itemBits]),("factor",toJson d),
    ("pairs",toJson pairs)]

def run (p : Instance) (four : p.graph.n=4) (sign : 0≤p.bound) (two : PartitionBinaryCNF.cap p=2)
    (complete : PartitionBinaryPlan.nonedges p.graph=[]) : IO Unit := do
  let view := PartitionProbes.partitionView
  let one := unitProduct (Solutions problem p)
  let normal := FreeThreePartition.output
  let raw := PartitionPayload.rawExact
  let strict := PartitionPayload.normalizedStrict
  let decision := PartitionPayload.decisionTrue
  let notes := [
    report (Q:=PartitionSum.problem) p normal normal (fun w => List.ofFn w.val) "normalized_exact" 1
      (one.trans (normalizedExactWitnesses four sign two complete)),
    report (Q:=PartitionOrientation.problem) p raw raw (fun w => List.ofFn w.val) "raw_exact" 1
      (one.trans (rawExactWitnesses four sign two complete)),
    report (Q:=PartitionOrientation.problem) p normal normal (fun w => List.ofFn w.val) "raw_strict" 2
      (rawStrictWitnesses four sign two complete),
    report (Q:=PartitionSum.problem) p strict strict (fun w => List.ofFn w.val) "normalized_strict" 2
      (normalizedStrictWitnesses four sign two complete)]
  let decisionData := Json.mkObj [("tape",toJson (List.ofFn decision.items)),
    ("size",toJson [decision.n,decision.itemBits,decision.n*decision.itemBits])]
  IO.println (Json.mkObj [("source",view.data p),("contracts",toJson notes),("decision",decisionData)]).compress

end AuditedPartitionFourPayload
'''


def replay_profile(p, observed):
    source = cube_reduction(p, 'subset-sum')
    exact = sum_to_partition(source.target)
    originals = sorted(oracle_models(p))
    assert len(originals) == 8
    assert observed['source'] == dict(n=4, bound=p.threshold, edges=list(map(list, p.graph.edges)))
    assert observed['decision'] == dict(tape=[], size=[0, 1, 0])
    assert observed['contracts'][0]['tape'] == list(exact.target.items)
    sizes = dict(normalized_exact=[7, 2, 14], raw_exact=[5, 2, 10],
                 raw_strict=[7, 2, 14], normalized_strict=[8, 2, 16])
    for row in observed['contracts']:
        policy, factor, tape = row['policy'], row['factor'], tuple(row['tape'])
        assert row['size'] == sizes[policy] == [len(tape), max(tape).bit_length(), len(tape)*max(tape).bit_length()]
        assert factor == (2 if policy.endswith('strict') else 1)
        expected, images = [], set()
        for w in originals:
            bits = source.encode(w)
            for tag in range(factor):
                if policy == 'raw_exact':
                    image = encode_three(bits)
                    back = decode_three(image)
                elif policy == 'normalized_strict':
                    code = sum(int(b) << i for i, b in enumerate(bits)) + (tag << 3)
                    mask = STRICT_MASKS[code]
                    image = tuple(bool(mask >> i & 1) for i in range(len(tape)))
                    decoded = STRICT_MASKS.index(sum(int(b) << i for i, b in enumerate(image)))
                    assert decoded >> 3 == tag
                    back = tuple(bool(decoded >> i & 1) for i in range(3))
                else:
                    canonical = exact.encode(bits)
                    image = tuple(not b for b in canonical) if tag else canonical
                    assert int(image[0]) == tag
                    back = exact.decode(tuple(not b for b in image) if image[0] else image)
                assert source.decode(back) == w
                images.add(image)
                expected.append([list(w), tag, list(image), list(w), tag])
        assert sorted(row['pairs']) == sorted(expected)
        raw = policy.startswith('raw')
        complete = set(worlds(tape))
        assert len(complete) == dynamic_raw(tape)
        assert images == (complete if raw else {w for w in complete if not w[0]})
        assert len(images) == factor * len(originals)
        if factor == 2:
            assert len(images) > len(originals)
    assert sum(len(row['pairs']) for row in observed['contracts']) == 48
    return sizes


def main():
    memory = limit_memory(1450)
    namespace = 'AuditedPartitionFourPayload'
    instance = clique(4, 2)
    with checked_build(ROOT, modules=('PartitionFourPayload', 'PartitionProbes'), inputs=INPUTS, receipts=(BINARY,),
                       local_roots=(HERE, *(ROOT/'research'/name for name in LOCAL)), namespace=namespace,
                       generated=PROBE, declarations=DECLARATIONS) as (replay, metadata):
        prelude = (f'import {namespace}\nopen NPFormal\n'
                   f'def input : CliquePartitionWords.Instance := {lean_cases([instance])[1:-1]}')
        [row] = replay(prelude, [f'  {namespace}.run input (by decide) (by decide) (by decide) (by decide)'], 1)
        sizes = replay_profile(instance, row)
    result = dict(successful=True, scope='Dense positive-weight Partition payload minima on the complete '
                  'four-vertex, two-block source. Raw and normalized witness conventions are independent.',
                  replay=dict(profiles=1, complete_target_inventories=4, pairs=48, sizes=sizes),
                  memory=memory, peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT/RECEIPT).write_text(json.dumps(result, indent=2, sort_keys=True)+'\n', encoding='utf-8')
    print(result['replay'], flush=True)


if __name__ == '__main__':
    main()
