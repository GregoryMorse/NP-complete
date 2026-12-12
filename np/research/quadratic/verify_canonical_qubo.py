"""Audit fixed-energy storage minima and replay the complete QUBO size vector."""

import json
from pathlib import Path

from np.formal.check_numeric_ilp import strict_equal
from np.optimality.memory import limit_memory, peak_memory
from np.registry import build_reduction
from np.research.circuits.registered_sat_circuit import lean_cnf
from np.research.lean_checked_replay import checked_build

from .verify_or_penalty import fixtures


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
NAME = 'AuditedCanonicalQubo'
CANONICAL = tuple('NPFormal.QuadraticCanonical.' + name for name in (
    'zero_moment','one_moment','two_moment','energy_determines_coefficients','support_minimum',
    'quadratic_rows_minimum',
))
FIELDS = tuple('NPFormal.QuadraticFieldWidths.' + name for name in (
    'exact_fits','fields_minimum','payload_minimum',
))
DEPENDENCIES = tuple('NPFormal.BinaryDependencyBound.' + name for name in (
    'boundary_bound','boundary_agrees','binary_gate_lower_bound','disjunction_lower_bound',
))
PRELUDE = '''import SatQuadraticParameters

def replayQuboParameterVector (_ : String) := NPFormal.SatQuadraticParameters.probe
'''


def main():
    memory = limit_memory(1450)
    cases = fixtures()
    calls = [f'  replayQuboParameterVector "{i}" {lean_cnf(p)}' for i,p in enumerate(cases)]
    with checked_build(
        ROOT, modules=('SatQuadraticParameters','QuadraticCanonical','BinaryDependencyBound'), local_roots=(HERE,),
        inputs=('research/quadratic/verify_canonical_qubo.py','research/circuits/registered_sat_circuit.py',
                'encodings/constraint_sizes.py','families/quadratic.py','transforms/constraints.py'),
        receipts=('results/quadratic-or-penalty-lean.json',),
        namespace=NAME, generated='import SatQuadraticParameters\nimport QuadraticCanonical\nimport BinaryDependencyBound\n',
        declarations=CANONICAL+FIELDS+DEPENDENCIES,
    ) as (replay, metadata):
        for observed,p in zip(replay(PRELUDE,calls,16),cases,strict=True):
            expected = build_reduction('C04-sat',p).target.parameters
            strict_equal(observed,expected)
    report = dict(successful=True,profiles=len(cases),memory=memory,peak_job_commit_bytes=peak_memory(),**metadata)
    (ROOT/'results/sat-qubo-normalization-lean.json').write_text(
        json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(f'{len(cases)} complete parameter vectors',flush=True)


if __name__ == '__main__':
    main()
