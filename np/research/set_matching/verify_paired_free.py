"""Audit the four-way private matching gadget and replay the SM10 substitution."""

import json
from itertools import product
from pathlib import Path

from np.families.boolean import TripleFormula
from np.families.set_matching import PerfectThreeMatching, models, matching_oracle, oracle_work
from np.optimality.memory import limit_memory, peak_memory
from np.research.lean_checked_replay import checked_build
from np.transforms.set_matching import exact_one_to_perfect_matching

from .paired_free import CUBE, pair_unused, paired_mask


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
NAMESPACE = 'MatchingPairedFreeAudit'
DECLARATIONS = tuple('NPFormal.MatchingPairedFree.' + name for name in (
    'codec','two_part_disjoint','minimum_part_size','minimum_triples_at_two','dimensions',
    'minimum_coordinate_payload','coordinate_payload_attained',
))
PROBE = """
import MatchingPairedFreeAudit
import Lean.Data.Json.FromToJson.Basic
open Lean NPFormal.MatchingPairedFree

def report : IO Unit := do
  let rows := cube.rows.map (fun (x,y,z) => [x.val,y.val,z.val])
  let masks := (List.finRange 4).map (fun i => (List.finRange 8).map (codec.encode i).val)
  IO.println (Json.mkObj [("rows",toJson rows),("masks",toJson masks)]).compress
"""


def replay_compiler():
    stats = dict(profiles=0,shrinking=0,labels_saved=0,same_payload=0,independent_targets=0)
    for domain in ('1-in-3sat','positive-1-in-3sat'):
        middle = -2 if domain == '1-in-3sat' else 2
        cases = [(n,()) for n in range(7)]
        cases.extend((n,((1,middle,3),)) for n in range(3,8))
        cases.extend([(6,((1,middle,3),(3,2,1))),(3,((1,1,1),)),(5,((1,1,2),))])
        for n,tape in cases:
            p = TripleFormula(n,tape,domain)
            base = exact_one_to_perfect_matching(p,source_id=domain)
            paired = pair_unused(p)
            assert len(paired.target.triples) == len(base.target.triples)
            difference = base.target.part_size-paired.target.part_size
            assert difference >= 0
            original = {w for w in product((False,True),repeat=n) if p.accepts(w)}
            target = set(models(paired.target))
            assert target == {paired.encode(w) for w in original}
            assert len(target) == len(original) and {paired.decode(w) for w in target} == original
            assert all(paired.encode(paired.decode(w)) == w for w in target)
            if oracle_work(paired.target,40_000) <= 40_000:
                assert target == set(matching_oracle(paired.target))
                stats['independent_targets'] += 1
            before = base.target.parameters['coordinate_payload_bits']
            after = paired.target.parameters['coordinate_payload_bits']
            assert after <= before
            stats['profiles'] += 1
            stats['shrinking'] += difference > 0
            stats['labels_saved'] += 3*difference
            stats['same_payload'] += before == after
    return stats


def main():
    memory = limit_memory(1450)
    expected = dict(rows=list(map(list,CUBE)),masks=[list(paired_mask(a,b)) for a,b in product((False,True),repeat=2)])
    assert set(map(tuple,expected['masks'])) == set(matching_oracle(PerfectThreeMatching(2,CUBE)))
    with checked_build(
        ROOT, modules=('MatchingPairedFree',), local_roots=(HERE,),
        inputs=('research/set_matching/verify_paired_free.py','research/set_matching/paired_free.py',
                'encodings/set_matching_sizes.py','families/boolean.py'),
        receipts=('results/matching-registered-routes-lean.json',),
        namespace=NAMESPACE, generated='import MatchingPairedFree\n', declarations=DECLARATIONS,
    ) as (replay, metadata):
        observed = replay(PROBE,['  report'],1)
        assert observed == [expected]
        stats = replay_compiler()
    (ROOT/'results/matching-paired-free-lean.json').write_text(
        json.dumps(dict(successful=True,replay=stats,memory=memory,peak_job_commit_bytes=peak_memory(),**metadata),
                   indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(stats,flush=True)


if __name__ == '__main__':
    main()
