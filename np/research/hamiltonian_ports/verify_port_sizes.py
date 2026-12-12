"""Audit duplicate-free sparse port emission and its exact counts."""

import json

from np.optimality.memory import limit_memory, peak_memory
from np.research.lean_checked_replay import checked_build

from .verify import HERE, ROOT
from .verify_sat_ports import RECEIPT as DIRECT_RECEIPT


MODULE = 'SatPortSizes'
RECEIPT = 'results/hamiltonian-port-size-lean.json'
PROOFS = tuple(f'NPFormal.PortGraph.{p}' for p in (
    'linePairs_nodup','bypassPairs_nodup','removed_pairs_length','rowEdges_length','emit_length',
    'emit_nodup','emitNumbered_nodup','emitNumbered_size',
)) + tuple(f'NPFormal.SatPortSizes.{p}' for p in (
    'occurrence_count','widths_sum','raw_sizes','gates_length','exactInput_sizes','live_exact_sizes',
))


def main():
    memory = limit_memory(1450)
    locals = ('hamiltonian_guarded_ports','exact_one_reverse','nae_reverse','triples')
    with checked_build(
        ROOT,modules=(MODULE,),local_roots=(HERE,*(ROOT/'research'/name for name in locals)),
        inputs=('research/hamiltonian_ports/verify_port_sizes.py',),receipts=(DIRECT_RECEIPT,),
        namespace='PortArcCountAudit',generated=f'import {MODULE}\n',declarations=PROOFS,
    ) as (_,metadata):
        source = json.loads((ROOT/DIRECT_RECEIPT).read_bytes())
        assert source['replay']['complete_python_targets'] == source['replay']['profiles']
    report = dict(successful=True,compared_profiles=source['replay']['profiles'],memory=memory,
                  peak_job_commit_bytes=peak_memory(),**metadata)
    (ROOT/RECEIPT).write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(f'Audited {len(PROOFS)} sparse size and support declarations.',flush=True)


if __name__ == '__main__':
    main()
