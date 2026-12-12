"""Replay all three registered one-hot partition compilers."""

import json

from np.optimality.memory import limit_memory, peak_memory
from np.registry import registry
from np.research.lean_checked_replay import checked_build

from .partition_cnf_routes import fixtures, lean_cases
from .verify_partition_cnf import DIRECT_INPUTS, HERE, LOCAL, ROOT, direct_profile


RECEIPT = 'results/clique-partition-one-hot-lean.json'
MODES = {'CP04-sat-direct':(False,False),'CP04-sat-compact':(False,True),'CP04-3sat-compact':(True,True)}
DECLARATIONS = tuple('NPFormal.'+term for term in (
    'PartitionOneHotDomains.read','PartitionOneHotDomains.rows_iff','PartitionOneHotDomains.predecessor',
    'PartitionOneHotRows.earlier_true','PartitionOneHotRows.grow','PartitionOneHotRows.compatible',
    'PartitionOneHotCNF.codec','PartitionOneHotCNF.width_three','PartitionOneHotCNF.sat',
    'PartitionOneHotCNF.three','PartitionOneHotCNF.live_costs',
))
INPUTS = (*DIRECT_INPUTS,'research/clique_partitions/verify_partition_one_hot.py','registry.py',
          'reductions.json','reduction_formulas.json','formulas.py')


def main():
    memory = limit_memory(1450)
    namespace = 'AuditedPartitionOneHot'
    program = '''import PartitionOneHotCNF
import PartitionProbes
namespace AuditedPartitionOneHot
open Lean NPFormal

def replay (id : String) (narrow compact : Bool) (cases : List CliquePartitionWords.Instance) : IO Unit := do
  let view := PartitionProbes.partitionView cases
  for p in cases do
    let built := PartitionOneHotCNF.build p narrow compact
    let pairs := if view.worlds p≤4096 then (view.models p).map (fun w =>
      let out := built.witnesses.encode w
      Json.arr #[view.word p w,toJson (List.ofFn out.val),view.word p (built.witnesses.decode out)]) else []
    IO.println (Json.mkObj [("id",toJson id),("source",view.data p),
      ("target",NumericRouteProbes.dataCNF built.target),("witnesses",toJson pairs)]).compress
end AuditedPartitionOneHot
'''
    cases = fixtures(True)
    entries = [r for r in registry()['implementations'] if r['id'] in MODES]
    assert set(MODES)=={r['id'] for r in entries}
    calls = []
    for r in entries:
        narrow,compact = MODES[r['id']]
        assert r['function']=='clique_partition_to_cnf' and r['counting']=='bijective'
        assert r['options']==dict(width_three=narrow,domain_encoding='compact' if compact else 'direct')
        for offset in range(0,len(cases),5):
            calls.append(f'  replay "{r["id"]}" {str(narrow).lower()} {str(compact).lower()} '
                         +lean_cases(cases[offset:offset+5]))
    roots = (HERE,*(ROOT/'research'/name for name in LOCAL))
    stats = dict(profiles=0,positive=0,negative=0,lean_pairs=0,native_pairs=0,lean_capped=0)
    with checked_build(ROOT,modules=('PartitionOneHotCNF','PartitionProbes'),inputs=INPUTS,receipts=(),
                       local_roots=roots,namespace=namespace,generated=program,declarations=DECLARATIONS) as (run, metadata):
        examples = ((r,p) for r in entries for p in cases)
        for observed,(r,p) in zip(run(f'import {namespace}\nopen NPFormal {namespace}\n',calls,1),examples,strict=True):
            direct_profile(r,p,observed,stats)
    result = dict(successful=True,replay=stats,direct_variants=[r['id'] for r in entries],
                  memory=memory,peak_job_commit_bytes=peak_memory(),**metadata)
    (ROOT/RECEIPT).write_text(json.dumps(result,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(result['replay'],flush=True)


if __name__=='__main__':
    main()
