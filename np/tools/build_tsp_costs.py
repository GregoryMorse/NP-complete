"""Register ordinary one-bit TSP costs and the separate positive metric form."""
import copy
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def update(data):
    original = next(e for e in data['implementations'] if e['id'] == 'H05')
    if original['function'] != 'hamiltonian_to_tsp' or original['counting'] != 'bijective':
        raise ValueError('unexpected original Hamiltonian/TSP contract')
    original.update(options={'zero_one':False},output_scenario='positive_metric',
        positive_metric_guaranteed=True,ordinary_default=False,
        lean_witness_theorem='NPFormal.HamiltonianCosts.reduction',
        lean_parameter_theorem='NPFormal.HamiltonianCosts.metric_parameters',
        size={'reference':'HAMILTONIAN_COSTS.md; N=n, M=n(n-1)/2, b_w=2, B=n, b_B=max(1,bit_length(n))'})
    evidence = original['evidence'].split('; ')
    for name in ('HAMILTONIAN_COSTS.md','tests/test_tsp_costs.py'):
        if name not in evidence:
            evidence.append(name)
    original['evidence'] = '; '.join(evidence)
    compact = copy.deepcopy(original)
    compact.update(id='H05Z',options={'zero_one':True},output_scenario='ordinary_unsigned',
        positive_metric_guaranteed=False,ordinary_default=True,
        parameter_formula_id='H05Z',
        lean_parameter_theorem='NPFormal.HamiltonianCosts.zero_one_parameters',
        lean_optimality_theorem='NPFormal.HamiltonianCosts.unsigned_format_optimum',
        optimality_status='minimum_complete_unsigned_format_with_injective_vertex_retention',
        size={'reference':'HAMILTONIAN_COSTS.md; N=n, M=n(n-1)/2, b_w=b_B=1, B=0; payload=M+1'})
    previous = [e for e in data['implementations'] if e['id'] == 'H05Z']
    if previous:
        if len(previous) != 1:
            raise ValueError('duplicate H05Z records')
        data['implementations'][data['implementations'].index(previous[0])] = compact
    else:
        data['implementations'].insert(data['implementations'].index(original)+1,compact)


def main():
    path = ROOT/'reductions.json'
    data = json.loads(path.read_text(encoding='utf-8'))
    update(data)
    path.write_text(json.dumps(data,indent=2)+'\n',encoding='utf-8')
    print('Registered H05Z (ordinary unsigned) and H05 (positive metric)')


if __name__ == '__main__':
    main()
