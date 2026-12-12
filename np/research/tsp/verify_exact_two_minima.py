"""Audit the isolated retained-port exactly-two CNF minima."""

import json

from np.optimality.memory import limit_memory, peak_memory
from np.research.lean_checked_replay import checked_build
from np.research.tsp.verify_degree_rows import RECEIPT as DEGREE_ROWS
from np.research.tsp.verify_tour_decoder import HERE, LOCAL, ROOT


RECEIPT = 'results/tsp-exact-two-minima-lean.json'
DECLARATIONS = tuple('NPFormal.ExactTwoLowerBounds.'+term for term in (
    'rejected_boundary_literal','bucket_disjoint','lower_bounds','direct_exact','direct_minimum',
    'direct_width_minimum','exact_count','no_strict_division',
))
INPUTS = ('research/tsp/verify_exact_two_minima.py','circuits.py','tsp_sizes.py')


def main():
    memory = limit_memory(1450)
    namespace = 'AuditedExactTwoMinima'
    program = f'import ExactTwoLowerBounds\nnamespace {namespace}\nend {namespace}\n'
    with checked_build(ROOT, modules=('ExactTwoLowerBounds',),
                       local_roots=(HERE, *(ROOT/'research'/name for name in LOCAL)), inputs=INPUTS,
                       receipts=(DEGREE_ROWS,), namespace=namespace, generated=program,
                       declarations=DECLARATIONS) as (_, metadata):
        pass
    result = dict(successful=True,memory=memory,peak_job_commit_bytes=peak_memory(),**metadata)
    (ROOT/RECEIPT).write_text(json.dumps(result,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(f'Audited {len(DECLARATIONS)} universal exact-two declarations',flush=True)


if __name__=='__main__':
    main()
