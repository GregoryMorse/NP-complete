"""Replay the scoped gate minima and the two AND lowering choices."""

import json
from itertools import product
from pathlib import Path

from np.circuits import CircuitCNF
from np.formal.check_csp_routes import bits
from np.formal.check_numeric_ilp import strict_equal
from np.optimality.memory import limit_memory, peak_memory
from np.research.lean_checked_replay import checked_build


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
NAME = 'AuditedCircuitGateMinimum'
DECLARATIONS = tuple('NPFormal.CircuitGateMinimum.' + name for name in (
    'direct_and_value', 'direct_and_shape', 'raw_direct_dominates', 'narrow_fold_dominates',
    'wide_row', 'helper_free_minimum', 'minimum_attained',
))
PRELUDE = '''import CircuitGateMinimumProbes
open NPFormal.CircuitGateMinimumProbes
'''


def fixtures():
    cases = [(n, tuple(range(1,n+1))) for n in range(2,7)]
    cases.extend(((2,(-2,1,-1,1)),(2,(-1,-1,-1)),(3,(1,1,1,1,1))))
    return [(n, row, narrow) for (n,row),narrow in product(cases,(False,True))]


def fixture_call(n, args, narrow):
    a, *rest = [f'{{var := {abs(lit)-1}, positive := {str(lit>0).lower()}}}' for lit in args]
    return f'  probe {str(narrow).lower()} {n} {a} [{",".join(rest)}]'


def emit(n, args, narrow, direct):
    c = CircuitCNF(n, width_three=narrow, constant=False)
    if direct:
        output = -c.or_gate(-lit for lit in args)
    else:
        output, *rest = args
        for arg in rest:
            output = c.and_gate(output, arg)
    c.clause((output,))
    q = c.finish()
    images = []
    accepted = set()
    for i in range(2**n):
        x = bits(i,n)
        lifted = c.evaluate(x)
        value = all(x[abs(lit)-1] == (lit>0) for lit in args)
        assert q.accepts(lifted) == value
        images.append([sum(1<<j for j,bit in enumerate(lifted) if bit),value])
        if value:
            accepted.add(lifted)
    assert accepted == {w for w in product((False,True),repeat=q.nvars) if q.accepts(w)}
    return dict(cnf=dict(n=q.nvars,clauses=list(map(list,q.clauses))),images=images)


def main():
    memory = limit_memory(1450)
    trials = fixtures()
    calls = [fixture_call(*p) for p in trials]
    with checked_build(
        ROOT, modules=('CircuitGateMinimumProbes',), local_roots=(HERE,),
        inputs=('research/circuits/verify_gate_minimum.py','circuits.py'),
        receipts=('results/circuit-cnf-lean.json',),
        namespace=NAME, generated='import CircuitGateMinimumProbes\n', declarations=DECLARATIONS,
    ) as (replay, metadata):
        checked = 0
        for row, (n, args, narrow) in zip(replay(PRELUDE,calls,8),trials,strict=True):
            expected = {key:emit(n,args,narrow,direct) for key,direct in (('direct',True),('fold',False))}
            strict_equal(row,expected)
            checked += 1
    report = dict(successful=True, profiles=checked,
                  target_inventories=2*checked, memory=memory, peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT/'results/circuit-gate-minimum-lean.json').write_text(
        json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(f'{checked} profiles and {2*checked} exhaustive target inventories',flush=True)


if __name__ == '__main__':
    main()
