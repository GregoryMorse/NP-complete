"""Replay the registered TSP arithmetic suffix, including literal order."""

from collections import Counter
import json

from np.optimality.memory import limit_memory, peak_memory
from np.research.lean_checked_replay import checked_build
from np.research.tsp.verify_sorted_tour import inventory
from np.research.tsp.verify_tour_decoder import HERE, ROOT
from np.tsp import tsp_to_cnf


RECEIPT = 'results/tsp-arithmetic-lean.json'
DECLARATIONS = tuple('NPFormal.TourArithmetic.'+name for name in (
    'max_fits', 'term_value', 'total', 'append_valid', 'append_bounded', 'append_parameters',
))
INPUTS = ('research/tsp/verify_tour_arithmetic.py', 'research/tsp/verify_tour_decoder.py',
          'research/tsp/verify_sorted_tour.py', 'tsp.py', 'tsp_sizes.py', 'circuits.py',
          'encodings/full_adder.py', 'encodings/cell_inputs.py')


def fixtures():
    for n, b in ((3, 1), (3, 3), (4, 2), (5, 1), (6, 3), (8, 2), (3, 128)):
        size = n*(n-1)//2
        top = (1 << b)-1
        seed = sum(((j*j+j//2+1) % (1 << b)) << (b*j) for j in range(size))
        if b>64:
            seed |= 1 << (b-1)
        maximum = n*top
        yield n, b, 0, 0
        yield n, b, seed, maximum//2
        yield n, b, seed, maximum-1
        yield n, b, (1 << (b*size))-1, maximum
        yield n, b, seed, 2*maximum+1


def check(observed, fixture, stats):
    n, b, seed, budget = fixture
    inputs = n*(n-1)//2
    source, _ = inventory(n, b, seed, budget)
    maximum = n*((1 << b)-1)
    vacuous, _ = inventory(n, b, seed, maximum)
    width = b+(n-1).bit_length()
    assert tuple(observed[k] for k in ('n', 'bits', 'seed', 'budget', 'width'))==(*fixture, width)
    extra = observed['variables']-inputs-1
    suffix = observed['suffix']
    if budget<maximum:
        cells = inputs*width
        checks = width-budget.bit_count()
        assert extra==3*cells+width-1
        assert len(suffix)==10*cells+3*(width-1)+checks
        assert sum(map(len, suffix))==30*cells+7*(width-1)+2*checks
        stats['active_profiles'] += 1
    else:
        assert extra==0 and not suffix
        stats['vacuous_profiles'] += 1
    for narrow in (False, True):
        for encoding in ('auto', 'direct', 'counter'):
            r = tsp_to_cnf(source, width_three=narrow, degree_encoding=encoding)
            p = tsp_to_cnf(vacuous, width_three=narrow, degree_encoding=encoding)
            shift = p.target.nvars-inputs-1
            assert tuple(r.target.clauses[:len(p.target.clauses)])==p.target.clauses
            assert r.target.nvars==observed['variables']+shift
            relocated = tuple(tuple((1 if l>0 else -1)*(abs(l)+shift) if abs(l)>inputs+1 else l
                                    for l in row) for row in suffix)
            assert relocated==r.target.clauses[len(p.target.clauses):]
            stats['production_clause_tapes'] += 1
            stats['clauses_compared'] += len(suffix)


def main():
    memory = limit_memory(1450)
    namespace = 'AuditedTourArithmetic'
    program = f'import TourArithmeticProbes\nnamespace {namespace}\nend {namespace}\n'
    prelude = f'import {namespace}\nopen NPFormal\n'
    profiles = list(fixtures())
    stats = Counter()
    from np.research.tsp.verify_tour_decoder import LOCAL, RECEIPT as decoder_receipt
    with checked_build(ROOT, modules=('TourArithmeticProbes',),
                       local_roots=(HERE, *(ROOT/'research'/name for name in LOCAL)),
                       inputs=INPUTS, receipts=(decoder_receipt,), namespace=namespace,
                       generated=program, declarations=DECLARATIONS) as (run, metadata):
        calls = [f'  TourArithmeticProbes.replay {n} {b} {seed} {k} (by decide)' for n,b,seed,k in profiles]
        for observed, fixture in zip(run(prelude, calls, 3), profiles, strict=True):
            check(observed, fixture, stats)
    result = dict(successful=True, replay=dict(stats), memory=memory, peak_job_commit_bytes=peak_memory(),
                  **metadata)
    (ROOT/RECEIPT).write_text(json.dumps(result, indent=2, sort_keys=True)+'\n', encoding='utf-8')
    print(result['replay'], flush=True)


if __name__=='__main__':
    main()
