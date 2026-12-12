"""Check that both SAT-to-cut layouts give simple graphs for every input."""

import json
from pathlib import Path

from np.optimality.memory import limit_memory, peak_memory
from np.research.lean_checked_replay import checked_build


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PROOFS = tuple('NPFormal.SatCutSimple.' + name for name in ('sat','weighted','zero_soft'))


def main():
    memory = limit_memory(1450)
    with checked_build(ROOT, modules=('SatCutSimple',), local_roots=(HERE,ROOT/'research/quadratic'),
                       inputs=('research/cuts/verify_sat_cut_simple.py',),
                       receipts=('results/sat-qubo-lean.json',), namespace='SatCutSimpleAudit',
                       generated='import SatCutSimple\n', declarations=PROOFS) as (_,metadata):
        pass
    report = dict(successful=True,memory=memory,peak_job_commit_bytes=peak_memory(),**metadata)
    (ROOT/'results/sat-cut-simple-lean.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print('Checked simplicity and zero-weight behavior of both SAT-to-cut layouts.',flush=True)


if __name__ == '__main__':
    main()
