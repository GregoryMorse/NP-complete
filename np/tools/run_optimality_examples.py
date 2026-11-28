"""Generate a small serial portfolio under a shared hard 2 GB worker cap."""
import json
import sys
from pathlib import Path
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT.parent))
from np.optimality.memory import limit_memory, peak_memory
from np.optimality.spec import named_spec
from np.optimality.exact import certify, certify_infeasible, search
from np.optimality.frontier import frontier


def main():
    budget = limit_memory(2000)
    folder = ROOT/'results/optimality'
    folder.mkdir(parents=True, exist_ok=True)
    cases = (
        ('or4_exact', 'or4', 1, 'exact', 1, 4),
        ('or4_decision', 'or4', 1, 'decision', 1, 2),
        ('or3_uniform2', 'or3', 1, 'uniform', 2, 1),
        ('or3_exact_one_aux', 'or3', 1, 'exact', 1, 2),
        ('or3_exact_no_aux', 'or3', 0, 'exact', 1, 1),
        ('and_gate', 'and-gate', 0, 'exact', 1, 3),
        ('or_gate', 'or-gate', 0, 'exact', 1, 3),
        ('xor_gate', 'xor-gate', 0, 'exact', 1, 4),
        ('or4_no_aux', 'or4', 0, 'exact', 1, 4),
        ('or4_uniform2_one_aux', 'or4', 1, 'uniform', 2, 4),
    )
    for key, name, auxiliary, contract, factor, bound in cases:
        spec = named_spec(name, auxiliary, 3, contract, factor)
        result = search(spec, bound)
        if result['status'] == 'infeasible_entire_template':
            proof = certify_infeasible(spec)
        elif result['status'] == 'minimum_found':
            proof = certify(spec, result['clauses'], prove_literals=True)
        else:
            raise AssertionError(f'expected a complete small result: {key}')
        saved = dict(specification=spec.json(), resources=spec.resources(), memory=budget,
                     synthesis=result, certificate=proof, peak_job_commit_bytes=peak_memory())
        (folder/f'{key}.json').write_text(json.dumps(saved, indent=2)+'\n', encoding='utf-8')
        print(key, result['status'], proof.get('size'), flush=True)
    result = frontier(named_spec('or4', 1), 4)
    (folder/'or4_frontier.json').write_text(json.dumps(result, indent=2)+'\n', encoding='utf-8')
    print('finite frontier', result['complete_within_bounds'], 'peak commit', peak_memory(), flush=True)


if __name__ == '__main__':
    main()
