"""Independent cost arithmetic, complete small tour worlds and typed reductions."""
import json
from itertools import product

from check_hamiltonian import _order, _positions
from np.graphs import Graph, brute_cycles
from np.registry import build_reduction
from np.tsp import TSP, brute_tours, tours
from np.verify import audit_witnesses


def check_fixtures(output):
    graphs, widths, cost_cases, tight_cases = set(), set(), set(), set()
    source_values = target_values = source_models = target_models = products = rebuilt = weights_checked = 0
    cost_budget_values = minimum_profiles = normalization_cases = below_cases = 0
    tight_source_values = tight_target_values = tight_profiles = tight_source_models = tight_models = tight_products = 0
    underflow = invalid_minimum = slack_support = nonmetric = False
    for line in output.splitlines():
        row = json.loads(line)
        if row['kind'] == 'width':
            n = row['n']
            if n in widths or row['bits'] != max(1, n.bit_length()):
                raise AssertionError('unsigned width is duplicated or differs from Python bit_length')
            widths.add(n)
        elif row['kind'] == 'hamiltonian':
            n, mask = row['n'], row['mask']
            if (n, mask) in graphs:
                raise AssertionError('duplicate graph-to-TSP profile')
            graphs.add((n, mask))
            graph = Graph(n, tuple(e for i, e in enumerate(_positions(n, False)) if mask & (1 << i)), False)
            reductions = {'metric': build_reduction('H05', graph), 'zero': build_reduction('H05Z', graph)}
            sources = set(brute_cycles(graph))
            targets = {}
            for name, r in reductions.items():
                target = r.target
                actual = set(brute_tours(target))
                if set(tours(target)) != actual:
                    raise AssertionError('native weighted solver differs from the permutation oracle')
                audit_witnesses(r, sources, actual)
                targets[name] = actual
                vector = (tuple(map(tuple, row[name+'_weights'])), row[name+'_budget'], row[name+'_weight_bits'],
                          row[name+'_budget_bits'], row[name+'_payload'])
                if vector != (target.weights, target.budget, target.bit_width, target.budget_bits,
                              target.parameters['integer_payload_bits']):
                    raise AssertionError('weighted Hamiltonian output/bit parameter mismatch')
                weights_checked += n*n
            if n >= 3 and row['zero_payload'] >= row['metric_payload']:
                raise AssertionError('one-bit encoding must have a strictly smaller positive-order payload')
            if (n, mask) == (4, 45):
                z = reductions['zero'].target
                if not (z.weights[0][2] > z.weights[0][1]+z.weights[1][2] and len(sources) == 1):
                    raise AssertionError('positive nonmetric control disappeared')
                nonmetric = True
            if [value['u'] for value in row['values']] != list(range(n**n)):
                raise AssertionError('graph-to-TSP function inventory incomplete')
            accepted = {'metric': set(), 'zero': set()}
            for value in row['values']:
                p = _order(n, value['u'])
                if tuple(value['order']) != p or value['source'] != (p in sources):
                    raise AssertionError('Hamiltonian source predicate mismatch')
                if sorted(p) == list(range(n)):
                    for name, r in reductions.items():
                        cost = sum(r.target.weights[p[i]][p[(i+1) % n]] for i in range(n))
                        if value[name+'_cost'] != cost:
                            raise AssertionError('tour cost differs from direct integer summation')
                if p in sources:
                    source_models += 1
                    for name, r in reductions.items():
                        if (tuple(value[name+'_image']), tuple(value[name+'_back'])) != (r.encode(p), p):
                            raise AssertionError('weighted source/target inverse mismatch')
                        products += 1
                for name, r in reductions.items():
                    if value[name] != (p in targets[name]):
                        raise AssertionError('ordinary TSP predicate mismatch')
                    if p in targets[name]:
                        accepted[name].add(p)
                        if (tuple(value[name+'_source']), tuple(value[name+'_rebuilt'])) != (r.decode(p), p):
                            raise AssertionError('weighted target/source inverse mismatch')
                        target_models += 1
                        rebuilt += 1
                    target_values += 1
                source_values += 1
            if accepted != targets:
                raise AssertionError('ordinary tour witness inventory incomplete')
        elif row['kind'] == 'cost':
            n, u, base = row['n'], row['u'], row['base']
            key = n, u, base
            if key in cost_cases:
                raise AssertionError('duplicate shifted-cost profile')
            cost_cases.add(key)
            values = [u//5**i % 5 for i in range(n)]
            total = sum(values)
            residual = sum(max(v-base, 0) for v in values)
            minimum = all(base <= v for v in values)
            if (row['values'], row['cost'], row['residual'], row['minimum'], row['tight'], row['constant']) != (
                    values, total, residual, minimum, total <= n*base, all(v == base for v in values)):
                raise AssertionError('cost shift/tight-bound evaluation mismatch')
            if minimum:
                if total != n*base+residual or row['tight'] != row['constant']:
                    raise AssertionError('valid lower cost must obey decomposition and tightness')
                minimum_profiles += 1
            if key == (1, 0, 1):
                if minimum or not row['tight'] or row['constant']:
                    raise AssertionError('missing-lower-bound counterexample disappeared')
                invalid_minimum = True
            if [v['budget'] for v in row['budgets']] != list(range(25)):
                raise AssertionError('shifted budget inventory incomplete')
            for value in row['budgets']:
                budget = value['budget']
                original, normalized = total <= budget, residual <= max(budget-n*base, 0)
                if (value['original'], value['normalized']) != (original, normalized):
                    raise AssertionError('shifted or original budget predicate mismatch')
                if minimum and budget >= n*base:
                    if original != normalized:
                        raise AssertionError('guarded cost normalization changed feasibility')
                    normalization_cases += 1
                if minimum and budget < n*base:
                    if original:
                        raise AssertionError('below-minimum budget admitted a witness')
                    below_cases += 1
                if key == (1, 1, 1) and budget == 0:
                    if original or not normalized:
                        raise AssertionError('saturating-budget underflow counterexample disappeared')
                    underflow = True
                cost_budget_values += 2
        elif row['kind'] == 'tight':
            a, b, c = row['weights']
            budget = row['budget']
            key = a, b, c, budget
            if key in tight_cases:
                raise AssertionError('duplicate tight-TSP arithmetic profile')
            tight_cases.add(key)
            base = min(a, b, c)
            is_tight = budget == 3*base
            if (row['base'], row['tight'], row['below']) != (base, is_tight, budget < 3*base):
                raise AssertionError('tight-support branch precondition mismatch')
            problem = TSP(((0, a, b), (a, 0, c), (b, c, 0)), budget, 2, 4)
            originals = set(brute_tours(problem))
            support = Graph(3, tuple(e for e, w in zip(_positions(3, False), (a, b, c)) if w == base), False)
            targets = set(brute_cycles(support))
            if tuple(map(tuple, row['support_edges'])) != support.edges:
                raise AssertionError('minimum-cost support graph mismatch')
            if budget < 3*base and originals:
                raise AssertionError('below-minimum TSP must have no tours')
            if is_tight:
                if originals != targets:
                    raise AssertionError('tight budget support graph changed complete tour set')
                tight_profiles += 1
            if key == (0, 1, 1, 2):
                if is_tight or (len(originals), len(targets)) != (1, 0):
                    raise AssertionError('non-tight support counterexample disappeared')
                slack_support = True
            if [v['u'] for v in row['values']] != list(range(27)):
                raise AssertionError('tight-TSP function inventory incomplete')
            found = set()
            for value in row['values']:
                p = _order(3, value['u'])
                if tuple(value['order']) != p or value['accepted'] != (p in originals):
                    raise AssertionError('weighted budget predicate mismatch')
                if sorted(p) == [0, 1, 2] and value['cost'] != a+b+c:
                    raise AssertionError('triangle tour integer sum mismatch')
                tight_source_models += p in originals
                tight_source_values += 1
                if is_tight:
                    if value['support'] != (p in targets):
                        raise AssertionError('tight support target predicate mismatch')
                    if p in originals:
                        if (tuple(value['image']), tuple(value['source_back'])) != (p, p):
                            raise AssertionError('tight support source inverse mismatch')
                        tight_products += 1
                    if p in targets:
                        found.add(p)
                        if (tuple(value['source']), tuple(value['target_back'])) != (p, p):
                            raise AssertionError('tight support target inverse mismatch')
                        tight_models += 1
                    tight_target_values += 1
                elif any(k in value for k in ('support', 'image', 'source_back', 'source', 'target_back')):
                    raise AssertionError('non-tight profile cannot claim the support reduction')
            if is_tight and found != targets:
                raise AssertionError('tight-support witness inventory incomplete')
        else:
            raise AssertionError('unknown TSP cost fixture kind')
    expected_graphs = {(n, m) for n in range(5) for m in range(2**len(_positions(n, False)))}
    positions = _positions(5, False)
    cycle = sum(1 << i for i, (u, v) in enumerate(positions) if v == (u+1) % 5 or u == (v+1) % 5)
    expected_graphs |= {(5, m) for m in (0, 2**len(positions)-1, cycle)}
    expected_widths = set(range(257)) | {2**i+d for i in range(1, 129) for d in (-1, 0, 1)}
    expected_costs = {(n, u, base) for n in range(5) for u in range(5**n) for base in range(6)}
    expected_tight = set(product(range(4), range(4), range(4), range(16)))
    if (graphs, widths, cost_cases, tight_cases) != (expected_graphs, expected_widths, expected_costs, expected_tight):
        raise AssertionError('TSP/width/cost fixture inventory incomplete')
    if not all((underflow, invalid_minimum, slack_support, nonmetric)):
        raise AssertionError('TSP premise/scenario counterexamples incomplete')
    return dict(graph_profiles=len(graphs), source_valuations=source_values, target_valuations=target_values,
        source_models=source_models, target_models=target_models, source_products=products,
        target_reconstructions=rebuilt, weight_entries=weights_checked, width_profiles=len(widths),
        cost_profiles=len(cost_cases), cost_budget_valuations=cost_budget_values, minimum_profiles=minimum_profiles,
        normalization_cases=normalization_cases, below_minimum_cases=below_cases, tight_profiles=len(tight_cases),
        tight_source_valuations=tight_source_values, tight_support_profiles=tight_profiles,
        tight_support_valuations=tight_target_values, tight_source_models=tight_source_models,
        tight_support_models=tight_models, tight_products=tight_products,
        underflow_counterexample=underflow, missing_minimum_counterexample=invalid_minimum,
        slack_support_counterexample=slack_support, nonmetric_positive_counterexample=nonmetric)


def check_guard_rejections(output):
    from fixture_guards import reject_corruptions
    graph = lambda r: r['kind'] == 'hamiltonian' and (r['n'], r['mask']) == (4, 45)
    tight = lambda r: r['kind'] == 'tight' and (r['weights'], r['budget']) == ([1, 1, 1], 3)
    slack = lambda r: r['kind'] == 'tight' and (r['weights'], r['budget']) == ([0, 1, 1], 2)
    underflow = lambda r: r['kind'] == 'cost' and (r['n'], r['u'], r['base']) == (1, 1, 1)
    lower = lambda r: r['kind'] == 'cost' and (r['n'], r['u'], r['base']) == (1, 0, 1)
    width = lambda r: r['kind'] == 'width' and r['n'] == 2**128
    empty = lambda r: r['kind'] == 'cost' and (r['n'], r['u'], r['base']) == (0, 0, 0)

    def bad_image(r):
        next(v for v in r['values'] if v['source'])['zero_image'][1] = 0

    def bad_decode(r):
        next(v for v in r['values'] if v['accepted'])['source'][1] = 0

    return reject_corruptions(output, check_fixtures, [
        ('wrong-large-unsigned-width', width, lambda r: r.update(bits=128)),
        ('wrong-metric-budget-width', graph, lambda r: r.update(metric_budget_bits=2)),
        ('wrong-zero-cost-budget', graph, lambda r: r.update(zero_budget=4)),
        ('wrong-graph-tour-encoder', graph, bad_image), ('wrong-support-decoder', tight, bad_decode),
        ('non-tight-support-admission', slack, lambda r: r.update(tight=True)),
        ('saturating-budget-counterexample-erased', underflow, lambda r: r['budgets'][0].update(normalized=False)),
        ('missing-lower-bound-admission', lower, lambda r: r.update(minimum=True)),
        ('omitted-empty-cost-profile', empty, None)])
