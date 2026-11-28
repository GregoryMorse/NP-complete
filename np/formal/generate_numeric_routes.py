"""Generate typed certificates for the registry's exact numeric compositions."""

from pathlib import Path
import json
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from np.routing import approved_fallback


NODES = {
    'sat': 'satProblem',
    '3sat': 'threeSatProblem',
    'binary-ilp': 'BinaryILP.problem',
    'knapsack': 'NumericILP.knapsackProblem',
    'partition': 'PartitionSum.problem',
    'subset-sum': 'NumericILP.sumProblem',
}

VIEWS = {'sat':'sat','3sat':'three','binary-ilp':'ilp','knapsack':'knapsack',
         'partition':'partition','subset-sum':'sum'}
PRIMITIVES = {
    'K25-sum-sat': ('sat', 'subset-sum', 'sat_to_subset_sum',
                    {'source_id':'sat'}, 'SatSubsetSum.reduction'),
    'K25-sum-3sat': ('3sat', 'subset-sum', 'sat_to_subset_sum',
                     {'source_id':'3sat'}, 'threeSatToSum'),
    'K25-sum-partition': ('subset-sum', 'partition', 'sum_to_partition',
                          {}, 'PartitionPolicy.reduction'),
    'K25-partition-sum': ('partition', 'subset-sum', 'partition_to_sum',
                          {}, 'PartitionPacked.reduction'),
    'K25-ilp-subset-sum': ('subset-sum', 'binary-ilp', 'numeric_to_ilp',
                           {'source_id':'subset-sum'}, 'NumericILP.sumReduction'),
    'K25-ilp-knapsack': ('knapsack', 'binary-ilp', 'numeric_to_ilp',
                         {'source_id':'knapsack'}, 'NumericILP.knapsackReduction'),
    'K25-sum-knapsack': ('subset-sum', 'knapsack', 'sum_to_knapsack',
                         {}, 'NumericILP.sumToKnapsackReduction'),
    'L02-sat': ('binary-ilp', 'sat', 'ilp_to_cnf',
                {'width_three':False,'encoding':'clausal'}, 'ModularILP.reduction false'),
    'L02-3sat': ('binary-ilp', '3sat', 'ilp_to_cnf',
                 {'width_three':True,'encoding':'clausal'}, 'ilpToThreeSat'),
    'L02P-sat': ('binary-ilp', 'sat', 'ilp_to_cnf',
                 {'width_three':True,'encoding':'clausal','target_id':'sat'}, 'ModularILP.reduction true'),
}


def validate_primitives(registry, primitives):
    current = {entry['id']: entry for entry in registry['implementations']}
    for identifier, (source, target, function, options, _) in primitives.items():
        entry = current[identifier]
        assert entry['counting'] == 'bijective', identifier
        assert (entry['source'],entry['target'],entry['function'],entry.get('options',{})) == (
            source,target,function,options), identifier


def exact_declaration(row, nodes, primitives):
    assert re.fullmatch(r'[A-Za-z0-9_-]+', row['id']), row['id']
    name = 'r_' + re.sub(r'[^A-Za-z0-9]', '_', row['id'])
    source, target = nodes[row['source']], nodes[row['target']]
    path = '.identity _'
    for step in reversed(row['steps']):
        term = primitives[step][4]
        path = f'.cons ({term}).toUniform ({path})'
    return name, [
        f'def {name} : Route {source} {target} :=',
        f'  {path}',
        '',
        f'theorem {name}_factor (input : ({source}).Instance) :',
        f'    (factorTrace {name} input).prod=1 := rfl',
        '',
        f'def {name}_witnesses (input : ({source}).Instance) :',
        f'    WitnessEquiv (Solutions {source} input) (Solutions {target} (evaluate {name} input)) :=',
        f'  exactWitnesses {name} input ({name}_factor input)',
        '',
    ]


def compile_routes(registry, routes):
    validate_primitives(registry, PRIMITIVES)
    declared = []
    probes = []
    output = ['import NPFormal.Numeric.NumericRoutes', 'set_option autoImplicit false',
              'set_option warningAsError true', '', 'namespace NPFormal.RegisteredNumericRoutes',
              'open ReductionRoute NumericRoutes', '']
    for row in routes['routes']:
        if not set(row['steps']) <= PRIMITIVES.keys():
            continue
        assert approved_fallback(row, registry), row['id']
        name, lines = exact_declaration(row, NODES, PRIMITIVES)
        assert name not in declared
        declared.append(name)
        probes.append(f'  probes "{row["id"]}" {name} {name}_factor {VIEWS[row["source"]]} {VIEWS[row["target"]]}')
        output.extend(lines)
    output += ['end NPFormal.RegisteredNumericRoutes', '']
    runner = ('import NPFormal.Numeric.RegisteredNumericRoutes\n'
              'import NPFormal.Testing.NumericRouteProbes\n'
              'open Lean NPFormal.RegisteredNumericRoutes NPFormal.NumericRouteProbes\n'
              'def main : IO Unit := IO.println (toJson (List.flatten [\n'
              + ',\n'.join(probes) + '\n])).compress\n')
    return '\n'.join(output), runner, declared


if __name__ == '__main__':
    source = ROOT/'np'
    text, runner, routes = compile_routes(
        json.loads((source/'reductions.json').read_text(encoding='utf-8')),
        json.loads((source/'routes.json').read_text(encoding='utf-8')))
    (Path(__file__).parent/'NPFormal/Numeric/RegisteredNumericRoutes.lean').write_text(text,encoding='utf-8')
    Path(__file__).with_name('NumericRouteFixtures.lean').write_text(runner,encoding='utf-8')
    print('Generated typed routes:',len(routes))
