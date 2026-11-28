"""One reproducible toy ablation, not a competitive benchmark campaign."""

import hashlib
import json
import sys
import time
from dataclasses import asdict
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT.parent))
from np.structural import HamiltonianModule,StructuralStats,models_with_structure
from np.tsp import TSP,tsp_to_cnf,brute_tours


def main():
    n=6
    source=TSP(tuple(tuple(0 if u==v else 1 for v in range(n)) for u in range(n)),n,1,3)
    reduction=tsp_to_cnf(source)
    module=HamiltonianModule(reduction,reduction.target)
    expected=set(brute_tours(source))
    records=[]
    for interval in (None,1,8,32):
        stats=StructuralStats()
        start=time.perf_counter()
        actual=list(models_with_structure(reduction.target,() if interval is None else (module,),
                                          check_every=interval or 1,stats=stats))
        elapsed=time.perf_counter()-start
        if len(actual)!=len(expected) or {reduction.decode(w) for w in actual}!=expected:
            raise AssertionError("benchmark witness/count mismatch")
        records.append({"check_every":interval,"model_count":len(actual),"seconds":elapsed,**asdict(stats)})
    data={"scope":"single tiny complete six-vertex unit-weight TSP encoding; same branching rule; one timing run per setting",
          "source":{"vertices":6,"weight_bits":1,"budget":6},"target_size":asdict(reduction.target.size),
          "clauses_sha256":hashlib.sha256(repr(reduction.target.clauses).encode()).hexdigest(),"records":records,
          "interpretation":"Node counts are deterministic here. Single-run timings are noisy; no held-out or broad speedup claim."}
    (ROOT/"results"/"structural_benchmark.json").write_text(json.dumps(data,indent=2)+"\n",encoding="utf-8")
    print(json.dumps(data,indent=2))


if __name__=="__main__":main()
