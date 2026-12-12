"""Check the SM08 incidence copy and both witness directions."""

from collections import Counter
import json

from np.families.set_matching import ExactThreeCover, exact_three_oracle
from np.lab import oracle_models
from np.optimality.memory import limit_memory, peak_memory
from np.registry import build_reduction
from np.research.lean_checked_replay import checked_build

from .registered_routes import lean_instance
from .verify_registered_routes import HERE, ROOT


RECEIPT = 'results/x3c-packing-lean.json'
DECLARATIONS = tuple('NPFormal.X3CPacking.'+name for name in (
    'packing_iff','selected_cover_size','agrees','reduction','dimensions','row_length','parameters',
    'threshold_forced','threshold_width_minimum',
))
INPUTS = ('research/set_matching/verify_x3c_packing.py','research/set_matching/registered_routes.py',
          'families/set_matching.py','transforms/set_matching.py','registry.py','formulas.py',
          'reductions.json','reduction_formulas.json')


def fixtures():
    rows = ((0,1,2),(3,4,5),(0,1,5),(2,3,4),(1,2,3))
    yield ExactThreeCover(0,())
    yield ExactThreeCover(3,())
    yield ExactThreeCover(3,((0,1,2),))
    for mask in range(1 << len(rows)):
        yield ExactThreeCover(6,tuple(row for i,row in enumerate(rows) if mask & (1 << i)))
    for u in (126,129):
        yield ExactThreeCover(u,((0,u-2,u-1),))


def check(p, shape, model_rows, report):
    r = build_reduction('SM08',p)
    q = r.target
    assert shape == q.parameters
    assert model_rows['source'] == dict(universe=p.universe,sets=list(map(list,p.sets)))
    assert model_rows['target'] == dict(universe=q.universe,sets=list(map(list,q.sets)),bound=q.threshold)
    source = set(exact_three_oracle(p))
    target = set(oracle_models(q))
    assert target == source
    assert model_rows['complete'] and model_rows['factors'] == [1]
    expected = set()
    for w in source:
        assert r.encode(w)==w and r.decode(w)==w and q.accepts(w)
        code = sum((1 << j) for j,on in enumerate(w) if on)
        expected.add((code,code,code))
    assert set(map(tuple,model_rows['forward'])) == set(map(tuple,model_rows['reverse'])) == expected
    report['profiles'] += 1
    report['witness_pairs'] += len(expected)
    report['positive' if expected else 'negative'] += 1


def main():
    memory = limit_memory(1450)
    namespace = 'AuditedX3CPacking'
    program = '''import X3CPacking
import MatchingProbes
namespace AuditedX3CPacking
open NPFormal
open ReductionRoute

def route : Route UniformThreeCover.problem SetPackingBridge.problem :=
  .cons X3CPacking.reduction.toUniform (.identity _)

def replay (p : UniformThreeCover.Instance) : IO Unit := do
  IO.println (SetPackingProbes.counts (evaluate route p)).compress
  CSPRouteProbes.probes "SM08" route (fun _ => rfl) (MatchingProbes.x3cView [p]) SetPackingProbes.packingView
end AuditedX3CPacking
'''
    prelude = f'import {namespace}\nopen NPFormal {namespace}\n'
    cases = list(fixtures())
    report = Counter()
    with checked_build(
        ROOT, modules=('X3CPacking','MatchingProbes'), inputs=INPUTS, receipts=(), local_roots=(HERE,),
        namespace=namespace, generated=program, declarations=DECLARATIONS,
    ) as (run, metadata):
        observed = iter(run(prelude,[f'  replay {lean_instance(p)}' for p in cases],8))
        for p,(shape,models) in zip(cases,zip(observed,observed,strict=True),strict=True):
            check(p,shape,models,report)
    result = dict(successful=True,replay=dict(report),memory=memory,peak_job_commit_bytes=peak_memory(),**metadata)
    (ROOT/RECEIPT).write_text(json.dumps(result,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(result['replay'],flush=True)


if __name__=='__main__':
    main()
