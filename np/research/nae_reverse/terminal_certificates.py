"""Replayable optimality certificates for an isolated ternary SAT terminal."""

import json
from pathlib import Path

from np.optimality.bounds import support_minimum
from np.optimality.exact import certify, certify_infeasible, verify_certificate
from np.optimality.memory import limit_memory
from np.optimality.relations import BooleanSpec
from np.optimality.sharing import lift_reference, lift_reference_infeasibility


ROOT = Path(__file__).resolve().parents[2]
RELATION = (False,) + (True,) * 7
EXACT = ((1, 2, -5), (-1, 5, 4), (-2, 5, 4), (5, 3, 4))
DECISION = ((1, 2, 5), (-5, 3, 4))


def spec(slots, contract, factor=1):
    return BooleanSpec(3, slots, 3, RELATION, contract, factor, 'nae', 'anchored')


def proofs():
    # Slot 4 is the shared reference; slot 5 is the only private helper.
    exact = certify(spec(2, 'exact'), EXACT, method='witness_cover')
    decision = certify(spec(2, 'decision'), DECISION, method='witness_cover')
    no_helper = certify_infeasible(spec(1, 'decision'))
    full_fiber = certify_infeasible(spec(2, 'uniform', 2))
    return {
        'anchored-exact': exact,
        'anchored-no-helper': no_helper,
        'anchored-decision-all-helpers': support_minimum(decision),
        'raw-uniform-two': lift_reference(exact),
        'raw-no-helper': lift_reference_infeasibility(no_helper),
        'raw-uniform-four-infeasible': lift_reference_infeasibility(full_fiber),
    }


def main():
    limit_memory(1450)
    folder = ROOT / 'results/optimality/nae_terminal'
    folder.mkdir(exist_ok=True)
    for label, proof in proofs().items():
        assert proof['independently_proven']
        verify_certificate(proof)
        path = folder / f'{label}.json'
        if not path.exists():
            path.write_text(json.dumps({'certificate': proof}, indent=2) + '\n', encoding='utf-8')
        else:
            verify_certificate(json.loads(path.read_bytes())['certificate'])
        print(label, proof.get('size'), flush=True)


if __name__ == '__main__':
    main()
