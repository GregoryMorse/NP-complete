"""Replay the SAT-to-QUBO energy tape and certify its local binary OR penalty."""

import json
from itertools import product
from pathlib import Path

from np.formal.check_csp_routes import bits
from np.model import CNF
from np.optimality.memory import limit_memory, peak_memory
from np.registry import build_reduction
from np.research.lean_checked_replay import checked_build


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
NAME = 'AuditedQuadraticOrPenalty'
DECLARATIONS = tuple('NPFormal.QuadraticOrPenalty.' + name for name in (
    'coefficient_form', 'form_suffices', 'coefficient_minimum', 'minima_attained',
    'terminal_correct', 'tape_zero', 'suffix_correct', 'formula_correct',
))
PRELUDE = '''import QuadraticOrPenalty
import Lean.Data.Json
open Lean NPFormal.QuadraticOrPenalty

def check (n bits : Nat) (rows : List (List Int)) : IO Unit := do
  let energies := (List.range (2^bits)).map (fun i =>
    formulaEnergy (fun lit => i.testBit (lit.natAbs-1) == decide (0<lit)) (n+1) rows)
  IO.println (toJson energies).compress
'''


def fixtures():
    cases = [CNF(0,()), CNF(0,((),)), CNF(3,()), CNF(3,((1,),(),(-1,2,-3))),
             CNF(3,((1,-3,1),(-1,3,-2),(2,),(-3,-3))),
             CNF(3,tuple(product((1,-1),(2,-2),(3,-3))))]
    for arity in range(1,4):
        cases.extend(CNF(2,(row,)) for row in product((-2,-1,1,2),repeat=arity))
    cases.extend((CNF(3,((2,2,-1,-3),(-1,3,1,3))),CNF(3,((-3,-3,-1,3,-1),))))
    return cases


def expected(problem, built):
    q = built.target
    assert q.budget == 0 and q.nvars == problem.nvars+sum(max(0,len(row)-2) for row in problem.clauses)
    worlds = [bits(i,q.nvars) for i in range(2**q.nvars)]
    costs = [q.value(w) for w in worlds]
    assert min(costs) >= 0
    target_words = {w for w,cost in zip(worlds,costs,strict=True) if cost == 0}
    source_words = {w for w in product((False,True),repeat=problem.nvars) if problem.accepts(w)}
    assert target_words == {built.encode(w) for w in source_words}
    assert len(target_words) == len(source_words)
    assert all(built.decode(built.encode(w)) == w for w in source_words)
    assert all(built.encode(built.decode(w)) == w for w in target_words)
    return costs


def main():
    memory = limit_memory(1450)
    cases = [(p,build_reduction(key,p)) for key in ('C04-sat','C04-3sat')
             for p in fixtures() if key == 'C04-sat' or p.is_3cnf]
    calls = [f'  check {p.nvars} {built.target.nvars} {list(map(list,p.clauses))}' for p,built in cases]
    with checked_build(
        ROOT, modules=('QuadraticOrPenalty','Lean.Data.Json'), local_roots=(HERE,),
        inputs=('research/quadratic/verify_or_penalty.py','transforms/constraints.py','families/quadratic.py'),
        receipts=(), namespace=NAME, generated='import QuadraticOrPenalty\n', declarations=DECLARATIONS,
    ) as (replay, metadata):
        assignments = 0
        for observed,(p,built) in zip(replay(PRELUDE,calls,16),cases,strict=True):
            assert observed == expected(p,built), (p,built.target.parameters)
            assignments += len(observed)
    report = dict(successful=True, profiles=len(cases), assignments=assignments, memory=memory,
                  peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT/'results/quadratic-or-penalty-lean.json').write_text(
        json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(f'{len(cases)} complete energy tapes, {assignments} assignments',flush=True)


if __name__ == '__main__':
    main()
