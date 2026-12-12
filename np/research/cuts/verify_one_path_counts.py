"""Check the local decision, exact-count and division distinction for one hard path."""

from itertools import product
from collections import Counter
import json
from pathlib import Path

from np.families.cut_paths import models
from np.families.cuts import MaxCut
from np.graphs import Graph
from np.model import CNF
from np.optimality.memory import limit_memory, peak_memory
from np.research.lean_checked_replay import checked_build
from np.transforms.cuts import cut_recipe


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PROOFS = tuple('NPFormal.OnePathCutCounts.' + name for name in (
    'complete','duplicate_free','one_path_cap','canonical_attains','zero_paths_can_exceed',
    'fiber_size','no_uniform_divisor',
))


def examples():
    for negative,a,b in product((False,True),repeat=3):
        edges = ((1,3),(2,4),(4,5),(3,5)) if negative else ((1,3),(2,4),(3,4))
        threshold = len(edges)-1+int(a != (b != negative))
        target = MaxCut(Graph(6 if negative else 5,edges,False),threshold)
        tally = sum(w[1:3] == (a,b) for w in models(target))
        yield dict(negative=negative,a=a,b=b,tally=tally)


def ternary_example():
    source = CNF(3,((1,2,3),))
    recipe = cut_recipe(source)
    n = recipe['variables']+1
    edges = []
    hard = 0
    for (a,b),amount in sorted(recipe['coeff'].items()):
        if amount == 1:
            edges.append((a,b))
            continue
        for _ in range(abs(amount)):
            clone,first = n,n+1
            edges.extend(((a,clone),(b,first)))
            if amount < 0:
                edges.extend(((first,n+2),(n+2,clone)))
                hard += 3
                n += 3
            else:
                edges.append((first,clone))
                hard += 2
                n += 2
    target = MaxCut(Graph(n,tuple(edges),False),recipe['threshold']-recipe['hard']+hard)
    fibers = Counter(w[1:4] for w in models(target))
    originals = {w for w in product((False,True),repeat=3) if source.accepts(w)}
    assert set(fibers) == originals
    total = sum(fibers.values())
    assert total == 2944 and total % len(originals) != 0
    return dict(vertices=n,edges=len(edges),threshold=target.threshold,source_count=len(originals),target_count=total,
                fiber_sizes=sorted(fibers.values()))


def main():
    memory = limit_memory(1450)
    expected = list(examples())
    calls = ['  probe ' + ' '.join(str(row[key]).lower() for key in ('negative','a','b')) for row in expected]
    prelude = '''import Lean.Data.Json
import OnePathCutCountAudit
open Lean NPFormal.OnePathCutCounts
def probe (negative a b : Bool) : IO Unit :=
  IO.println (Json.mkObj [("negative",toJson negative),("a",toJson a),("b",toJson b),
    ("tally",toJson (tally negative a b))]).compress
'''
    with checked_build(ROOT, modules=('OnePathCutCounts',), local_roots=(HERE,ROOT/'research/quadratic'),
                       inputs=('research/cuts/verify_one_path_counts.py','families/cuts.py','families/cut_paths.py',
                               'transforms/cuts.py'),
                       receipts=(), namespace='OnePathCutCountAudit', generated='import OnePathCutCounts\n',
                       declarations=PROOFS) as (replay,metadata):
        assert replay(prelude,calls,len(calls)) == expected
    ternary = ternary_example()
    report = dict(successful=True,memory=memory,peak_job_commit_bytes=peak_memory(),cases=expected,
                  ternary=ternary,**metadata)
    (ROOT/'results/cut-one-path-counts-lean.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(ternary,flush=True)


if __name__ == '__main__':
    main()
