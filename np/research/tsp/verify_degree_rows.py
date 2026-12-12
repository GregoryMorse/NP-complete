"""Verify exactly-two clauses and replay both TSP degree encoders."""

import json
from math import comb

from np.optimality.memory import limit_memory, peak_memory
from np.research.lean_checked_replay import checked_build
from np.research.tsp.verify_tour_decoder import HERE, LOCAL, RECEIPT as DECODER, ROOT
from np.tsp import TSP, tsp_to_cnf


RECEIPT = 'results/tsp-degree-rows-lean.json'
DECLARATIONS = tuple('NPFormal.'+name for name in (
    'ExactTwoRows.raw_valid', 'ExactTwoRows.valid', 'ExactTwoRows.raw_parameters',
    'TourDegreeRows.incident_card', 'TourDegreeRows.raw_valid', 'TourDegreeRows.append_valid',
    'ExactTwoCounter.valid_count', 'TourDegreeCounter.append_valid', 'TourDegreeCounter.automatic_valid',
))
INPUTS = ('research/tsp/verify_degree_rows.py', 'tsp.py', 'tsp_sizes.py', 'circuits.py')


def main():
    memory = limit_memory(1450)
    namespace = 'AuditedTourDegreeRows'
    program = f'import TourDegreeProbes\nnamespace {namespace}\nend {namespace}\n'
    prelude = f'import {namespace}\nopen NPFormal\n'
    fixtures = [(n,narrow,kind) for n in range(3, 11) for narrow in (False,True)
                for kind in ('direct','counter','auto')]
    rows_compared = 0
    with checked_build(ROOT, modules=('TourDegreeProbes',),
                       local_roots=(HERE, *(ROOT/'research'/name for name in LOCAL)),
                       inputs=INPUTS, receipts=(DECODER,), namespace=namespace,
                       generated=program, declarations=DECLARATIONS) as (run, metadata):
        calls = [f'  TourDegreeProbes.replay {n} {str(narrow).lower()} "{kind}"' for n,narrow,kind in fixtures]
        for observed,(n,narrow,kind) in zip(run(prelude, calls, 6), fixtures, strict=True):
            source = TSP([[0]*n for _ in range(n)], n, 1, n.bit_length())
            compiled = tsp_to_cnf(source, width_three=narrow, degree_encoding=kind)
            d = n-1
            counter = kind=='counter' or (kind=='auto' and n>=(6 if narrow else 8))
            if counter and d>=3:
                helpers, clauses, occurrences = n*(3*d-5), 1+n*(10*d-16), 1+n*(23*d-38)
            else:
                helpers = n*d*max(0,d-4) if narrow else 0
                clauses = 1+n*(d+comb(d,3))+3*helpers
                occurrences = 1+n*(d*(d-1)+3*comb(d,3))+6*helpers
            prefix = compiled.target.clauses[:clauses]
            assert observed==dict(n=n, narrow=narrow, encoding=kind, variables=comb(n,2)+1+helpers,
                                  prefix=[list(row) for row in prefix])
            assert sum(map(len,prefix))==occurrences
            rows_compared += clauses
    result = dict(successful=True, replay=dict(profiles=len(fixtures), clauses_compared=rows_compared),
                  memory=memory, peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT/RECEIPT).write_text(json.dumps(result, indent=2, sort_keys=True)+'\n', encoding='utf-8')
    print(result['replay'], flush=True)


if __name__=='__main__':
    main()
