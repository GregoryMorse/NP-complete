"""Compare the normalized-coloring encoders and complete small witness sets."""

from collections import Counter
from dataclasses import replace
import json

from np.families.coloring import Coloring
from np.formulas import predict_parameters
from np.graphs import Graph
from np.lab import models, oracle_models
from np.optimality.memory import limit_memory, peak_memory
from np.registry import build_reduction, registry
from np.research.clique_partitions.verify_partition_cnf import image
from np.research.lean_checked_replay import checked_build

from .normalized_sizes import closed_sizes
from .raw_coloring_routes import lean_instance
from .verify_normalized_layout import HERE, ROOT, fixtures, selected
from .verify_raw_coloring import cnf_packet, graph_packet


RECEIPT = 'results/normalized-color-cnf-lean.json'
DECLARATIONS = tuple('NPFormal.'+term for term in (
    'NormalizedWordGates.comparison_correct','NormalizedWordGates.increment_correct',
    'NormalizedGrowCheck.comparisons','NormalizedGrowCheck.check',
    'NormalizedColorTape.guard_valid','NormalizedColorTape.remember_history',
    'NormalizedColorPrefix.root_valid','NormalizedColorPrefix.seen','NormalizedColorPrefix.checked',
    'NormalizedColorPrefix.valid','NormalizedColorCNF.inputs','NormalizedColorCNF.sat',
    'NormalizedColorCNF.three','NormalizedColorCNF.fixedSat','NormalizedColorCNF.fixedWidthThree',
))
INPUTS = ('research/color_tables/verify_normalized_cnf.py','research/color_tables/verify_normalized_layout.py',
          'research/color_tables/normalized_sizes.py','research/color_tables/verify_raw_coloring.py',
          'research/color_tables/raw_coloring_routes.py','research/clique_partitions/verify_partition_cnf.py',
          'encodings/functional.py','families/coloring.py','circuits.py','registry.py','reductions.json',
          'formulas.py','reduction_formulas.json','lab.py','solvers.py')


def examples(kind):
    yield from fixtures(kind)
    if kind=='normalized-graph-coloring':
        yield Coloring(Graph(3,((0,2),),False),1 << 128,(),kind)


def check(entry, p, observed, report):
    built = build_reduction(entry['id'],p)
    f = built.target
    assert observed['id']==entry['id'] and observed['source']==graph_packet(p)
    assert observed['target']==cnf_packet(f)
    parameters = f.parameters
    assert predict_parameters(entry,p)==parameters
    assert closed_sizes(p,width_three=entry['options']['width_three'])==tuple(parameters[k] for k in ('n','m','L','k'))
    oracle_input = p
    if p.kind=='normalized-graph-coloring' and p.colors>p.graph.nvertices:
        oracle_input = replace(p,colors=p.graph.nvertices)
    originals = set(oracle_models(oracle_input))
    assert all(p.accepts(w) for w in originals)
    pairs = image(built,originals)
    assert set(models(f))==set(pairs.values())
    assert sorted(observed['witnesses'])==sorted([list(w),list(out),list(w)] for w,out in pairs.items())
    report['profiles'] += 1
    report['clauses'] += f.size.clauses
    report['pairs'] += len(pairs)
    report['positive' if originals else 'negative'] += 1


def main():
    memory = limit_memory(1450)
    entries = selected(registry())
    assert len(entries)==4 and all(r['options']==dict(source_id=r['source'],width_three=r['target']=='3sat') for r in entries)
    namespace = 'AuditedNormalizedColorCNF'
    program = '''import NormalizedColorCNF
import PartitionProbes
namespace AuditedNormalizedColorCNF
open Lean NPFormal

def replay (id : String) (narrow : Bool) (cases : List CliquePartitionWords.Coloring) : IO Unit := do
  let view := PartitionProbes.colorView cases
  for p in cases do
    let built := NormalizedColorCNF.build p narrow
    let pairs := if view.worlds p≤4096 then (view.models p).map (fun w =>
      let out := built.witnesses.encode w
      Json.arr #[view.word p w,toJson (List.ofFn out.val),view.word p (built.witnesses.decode out)]) else []
    IO.println (Json.mkObj [("id",toJson id),("source",view.data p),
      ("target",NumericRouteProbes.dataCNF built.target),("witnesses",toJson pairs)]).compress
end AuditedNormalizedColorCNF
'''
    prelude = f'import {namespace}\nopen NPFormal {namespace}\n'
    calls = []
    requested = []
    for r in entries:
        cases = list(examples(r['source']))
        requested.extend((r,p) for p in cases)
        narrow = str(r['options']['width_three']).lower()
        for offset in range(0,len(cases),6):
            batch = ','.join(lean_instance(p) for p in cases[offset:offset+6])
            calls.append(f'  replay "{r["id"]}" {narrow} [{batch}]')
    roots = (HERE,*(ROOT/'research'/name for name in ('clique_partitions','graph_deletion','circuits')))
    stats = Counter()
    with checked_build(ROOT,modules=('NormalizedColorCNF','PartitionProbes'),inputs=INPUTS,receipts=(),
                       local_roots=roots,namespace=namespace,generated=program,declarations=DECLARATIONS) as (run, metadata):
        for observed,(r,p) in zip(run(prelude,calls,1),requested,strict=True):
            check(r,p,observed,stats)
    result = dict(successful=True,replay=dict(stats),direct_variants=[r['id'] for r in entries],
                  memory=memory,peak_job_commit_bytes=peak_memory(),**metadata)
    (ROOT/RECEIPT).write_text(json.dumps(result,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(result['replay'],flush=True)


if __name__=='__main__':
    main()
