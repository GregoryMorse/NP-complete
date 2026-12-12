"""Replay the two edge-free strict divisors and the smallest Pareto cases."""

import json
from itertools import product

from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor, decode_with_tag, encode_with_tag, recover_count
from np.research.lean_checked_replay import checked_build

from . import fifteen, fifteen_subset_small
from .verify_fifteen import clusters, cover
from .verify_subsets import LOCAL, ROOT, RECEIPT as SUBSETS, inventory, target_packet


RECEIPT = 'results/ranked-choice-fifteen-subset-small-lean.json'
NAMESPACE = 'AuditedRankedChoiceSubsetSmall'
DECLARATIONS = tuple('NPFormal.SmallSubsetFrontier.' + name for name in (
    'order_six', 'normalized_threshold_live', 'strict0_complete', 'zeroConflicts_count',
    'zeroConflicts_vector', 'factor_count', 'divisorCode', 'divided', 'strict1_minimum',
))

PROGRAM = '''
import SmallSubsetFrontier
import Lean.Data.Json
namespace AuditedRankedChoiceSubsetSmall
open Lean NPFormal SmallSubsetFrontier
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0

def targetData (p : SubsetDuality.Instance) : Json := Json.mkObj [
  ("n",toJson p.graph.n),("threshold",toJson p.bound),
  ("edges",toJson ((ThreeColorExtension.edges p.graph).map (fun (u,v) => [u.val,v.val])))]

def packet (kind : SubsetDuality.Kind) (b : Fin 2) : Json :=
  let e := divisorCode kind b
  let data := (List.finRange (RankedFifteenBounds.amount b.val)).flatMap fun i =>
    (List.finRange (factor b)).map fun tag =>
      let word := e.encode (i,tag)
      let back := e.decode word
      Json.arr #[toJson i.val,toJson tag.val,toJson (List.ofFn word.val),toJson back.1.val,toJson back.2.val]
  Json.mkObj [("target",targetData (zeroConflicts kind)),("factor",toJson (factor b)),("pairs",toJson data)]

def probe (b : Fin 2) : IO Unit := do
  IO.println (Json.mkObj [("independent-set",packet .independent b),("vertex-cover",packet .cover b)]).compress

end AuditedRankedChoiceSubsetSmall
'''


def check(b, observed):
    pairs = 0
    sources = [cover(b), *(p for p, _ in clusters((3, 5) + (2,) * b))]
    for source in sources:
        _, plan, negate = fifteen.analyze(source)
        q = 15 << b
        assert plan.count == q
        actual = {w for w in product((False, True), repeat=plan.rows) if source.accepts(w)}
        by_rank = []
        for i in range(q):
            w = plan.unrank(i)
            by_rank.append(tuple(not bit for bit in w) if negate else w)
        assert set(by_rank) == actual and len(actual) == q
        for kind in ('independent-set', 'vertex-cover'):
            r = fifteen_subset_small.build(source, kind=kind)
            assert r.target.graph.nvertices == 7 and not r.target.graph.edges
            assert target_packet(r.target) == observed[kind]['target']
            assert count_factor(r) == observed[kind]['factor'] == 8 >> b
            assert r.counting == 'constant_factor' and r.predicted_size == r.target.size
            images = set()
            for i, tag, image, back, tag_back in observed[kind]['pairs']:
                assert (i, tag) == (back, tag_back)
                w = by_rank[i]
                word = encode_with_tag(r, w, tag)
                assert list(word) == image and decode_with_tag(r, word) == (w, tag)
                images.add(word)
            assert images == inventory(r.target) and len(images) == 120 > q
            assert recover_count(r,len(images)) == len(actual)
            invalid = (kind == 'vertex-cover',) * 7
            try:
                r.decode(invalid)
            except ValueError:
                pass
            else:
                raise AssertionError('the decoder accepted an invalid threshold witness')
            pairs += len(images)
    return pairs


def main():
    memory = limit_memory(1450)
    roots = tuple(dict.fromkeys(ROOT/'research'/name for name in (
        'ranked_choices', 'color_tables', 'tsp', 'long_walks', 'mixed_radix', 'set_matching',
        'clique_partitions', *LOCAL, 'exact_cover_columns/formal',
    )))
    inputs = ('research/ranked_choices/fifteen_subset_small.py','research/ranked_choices/verify_subset_small.py')
    with checked_build(ROOT,modules=('SmallSubsetFrontier',),inputs=inputs,receipts=(SUBSETS,),
                       local_roots=roots,namespace=NAMESPACE,generated=PROGRAM,
                       declarations=DECLARATIONS) as (replay,metadata):
        prefix = f'import {NAMESPACE}\nopen {NAMESPACE}'
        rows = replay(prefix, ['  probe 0','  probe 1'],2)
        pairs = sum(check(b,row) for b,row in enumerate(rows))
        for source, kind in ((cover(2),'independent-set'),(cover(0),'clique')):
            try:
                fifteen_subset_small.build(source,kind=kind)
            except ValueError:
                continue
            raise AssertionError('the edge-free compiler accepted an inapplicable profile')
    result = dict(successful=True, scope='Full strict vertex/edge Pareto frontier at source counts '
                  '15 and 30 for Independent Set and Vertex Cover, using every positive integer '
                  'divisor greater than one. The edge-free count is 120 in both cases.',
                  replay=dict(source_profiles=12,target_inventories=24,lean_pairs=pairs),
                  memory=memory,peak_job_commit_bytes=peak_memory(),**metadata)
    (ROOT/RECEIPT).write_text(json.dumps(result,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(result['replay'],flush=True)


if __name__ == '__main__':
    main()
