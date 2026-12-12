"""Exhaust all recoverable count contracts for an isolated signed NAE OR3 terminal."""

import json
from hashlib import sha256
from itertools import combinations
from math import comb

from np.optimality.memory import limit_memory, peak_memory
from np.optimality.relations import BooleanSpec
from np.optimality.spec import boundary_masks, fibers, semantic_catalog

from .terminal_certificates import DECISION, EXACT, RELATION, ROOT, spec


def prove_no_three():
    # All three inputs and the reference must appear. At most five of the
    # nine occurrences can introduce distinct private helpers. Padding
    # unused helpers multiplies all fibers by the same power of two.
    bounded = spec(6, 'decision')
    negative, *positive = boundary_masks(bounded)
    catalogue = semantic_catalog(bounded)
    viable = [mask for _, mask in catalogue if all(fiber & ~mask for fiber in positive)]
    by_size = {}

    for size in range(1, 4):
        projects = 0
        for rows in combinations(viable, size):
            rejected = 0
            for mask in rows:
                rejected |= mask
            if negative & ~rejected:
                continue
            counts = [(fiber & ~rejected).bit_count() for fiber in positive]
            if 0 in counts:
                continue
            projects += 1
            if len(set(counts)) == 1:
                raise AssertionError((rows, counts))
        by_size[str(size)] = {'tested': comb(len(viable), size), 'decision': projects}

    return {'private_helpers_in_replay': 5, 'semantic_rows': len(catalogue),
            'viable_rows': len(viable), 'by_triple_count': by_size}


def main():
    memory = limit_memory(1450)
    exact = fibers(spec(2, 'exact'), EXACT)
    raw = fibers(BooleanSpec(3, 2, 3, RELATION, 'uniform', 2, 'nae', 'free'), EXACT)
    decision = fibers(spec(2, 'decision'), DECISION)
    assert exact == (0,) + (1,) * 7
    assert raw == (0,) + (2,) * 7
    assert decision[0] == 0 and set(decision[1:]) == {1, 2}
    report = {
        'successful': True,
        'scope': 'Isolated OR3 with retained distinct inputs and one explicit reference.',
        'minimum_for_any_positive_uniform_factor': 4,
        'minimum_literal_occurrences_for_any_positive_uniform_factor': 12,
        'anchored_exact_fibers': exact,
        'raw_factor_two_fibers': raw,
        'anchored_decision_fibers': decision,
        'replay': prove_no_three(),
        'memory': memory,
        'peak_job_commit_bytes': peak_memory(),
        'sha256': {name: sha256((ROOT / name).read_bytes()).hexdigest() for name in (
            'research/nae_reverse/terminal_uniform.py',
            'research/nae_reverse/terminal_certificates.py',
            'optimality/spec.py',
            'optimality/relations.py',
        )},
    }
    (ROOT / 'results/nae-terminal-uniform.json').write_text(
        json.dumps(report, indent=2) + '\n', encoding='utf-8',
    )
    print(json.dumps(report['replay'], indent=2))


if __name__ == '__main__':
    main()
