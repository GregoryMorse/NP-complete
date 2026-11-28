"""Tiny scheduling ablation, not a SAT Competition performance result."""
import hashlib
import json
import platform
import sys
import time
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT.parent))
from np.classic import BinaryILP,ilp_to_cnf,count
from np.linear_transfer import LinearModule
from np.structural import models_with_structure,StructuralStats


def main():
    p=BinaryILP(6,((2,)*6,(-1,-1,-1,0,0,0)),(5,-1),3,4)
    reduction=ilp_to_cnf(p);module=LinearModule(reduction,reduction.target)
    rows=[];reference=None
    for interval in (None,1,8,32):
        stats=StructuralStats();start=time.perf_counter()
        solutions=set(models_with_structure(reduction.target,() if interval is None else (module,),check_every=interval or 1,stats=stats))
        elapsed=time.perf_counter()-start
        if reference is None:reference=solutions
        if solutions!=reference or len(solutions)!=count(p):raise AssertionError('changed model set')
        rows.append(dict(check_every=interval,models=len(solutions),seconds=elapsed,stats=vars(stats)))
    files=('classic.py','linear_transfer.py','structural.py','tools/benchmark_linear.py')
    result=dict(snapshot='2026-10-27',python=sys.version,platform=platform.platform(),source_parameters=p.parameters,
                target_parameters=reduction.target.parameters,runs=rows,
                scope='One tiny fixed count instance, one timing run per schedule; no general speedup or competition claim.',
                sha256={name:hashlib.sha256((ROOT/name).read_bytes()).hexdigest() for name in files})
    (ROOT/'results/linear_benchmark.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(rows,indent=2))


if __name__=='__main__':main()
