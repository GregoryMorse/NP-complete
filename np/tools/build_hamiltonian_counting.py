"""Admit the Hamiltonian orbit contracts already proved by the Lean adapters."""

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT.parent))


def upgrade_entries(data):
    changed = []
    for entry in data['implementations']:
        fn, options = entry['function'], entry.get('options', {})
        matrix = fn == 'cycle_to_cnf' and (
            not options.get('root', True) or (
                entry['source'] == 'undirected-hamiltonian-cycle'
                and not options.get('canonical_orientation', True)))
        if not matrix and fn != 'undirected_to_directed':
            continue
        if entry['counting'] not in ('decision_only', 'constant_factor'):
            raise ValueError('unexpected existing Hamiltonian counting contract')
        entry.update(counting='constant_factor', uniform_fiber_proved=True,
                     tagged_witnesses=True, runtime_tagged_inverse_tests=True)
        if matrix:
            directed = entry['source'] == 'directed-hamiltonian-cycle'
            rooted = options.get('root', True)
            entry.update(count_factor_kind='hamiltonian_orbit', count_factor_formula=(
                '1 if n_v<2 else n_v' if directed else
                '1 if n_v<3 else 2' if rooted else '1 if n_v<3 else 2*n_v'),
                lean_count_theorem='NPFormal.HamiltonianVariants.recover_count',
                lean_witness_theorem=('NPFormal.HamiltonianVariants.threeReduction'
                    if options.get('width_three', False) else 'NPFormal.HamiltonianVariants.reduction'),
                tag_convention='phase*n_v+position_of_zero; omit fixed coordinates; small-graph factor one')
            entry.pop('count_factor', None)
        else:
            entry.update(count_factor=2,
                lean_count_theorem='NPFormal.BidirectedHamiltonian.recover_count',
                lean_witness_theorem='NPFormal.BidirectedHamiltonian.reduction',
                tag_convention='rooted reversal phase; factor two including empty cases')
        evidence = entry['evidence'].split('; ')
        for name in ('research/hamiltonian_symmetry_proof.md', 'tests/test_hamiltonian_counting.py'):
            if name not in evidence:
                evidence.append(name)
        entry['evidence'] = '; '.join(evidence)
        changed.append(entry['id'])
    expected = {'H04D', 'H01D-dhc-sat', 'H01D-dhc-3sat', 'H01D-uhc-sat',
                'H01D-uhc-3sat', 'H01U-uhc-sat', 'H01U-uhc-3sat'}
    if set(changed) != expected or len(changed) != len(expected):
        raise ValueError('Hamiltonian admission inventory changed')
    return changed


def main():
    path = ROOT/'reductions.json'
    data = json.loads(path.read_text(encoding='utf-8'))
    changed = upgrade_entries(data)
    path.write_text(json.dumps(data, indent=2)+'\n', encoding='utf-8')
    print('Admitted', len(changed), 'proved Hamiltonian count contracts')


if __name__ == '__main__':
    main()
