"""Compare actual integer matrices, complete witnesses and boundary compaction."""
from collections import Counter
from itertools import product
import json

from check_hamiltonian import _positions
from check_subsets import EXTRA_GRAPHS, KINDS, thresholds
from np.classic import BinaryILP, VertexSubset, brute_witnesses, ilp_models, signed_bits, subset_to_ilp
from np.graphs import Graph
from np.verify import audit_witnesses


def graphs():
    return {(n, m) for n in range(5) for m in range(2**len(_positions(n, False)))} | EXTRA_GRAPHS


def linear_cases():
    result = {}
    for n in range(3):
        for u in range(5**n):
            row = tuple(u//5**i % 5-2 for i in range(n))
            for r in range(9):
                result[f'single/{n}/{u}/{r}'] = n, (row,), (r-4,)
    for n in range(4):
        result[f'free/{n}'] = n, (), ()
    result.update({
        'repeated': (2, ((1, 0), (1, 0)), (0, 0)),
        'contradictory': (2, ((1, 0), (-1, 0)), (0, -1)),
        'zero-true': (3, ((0, 0, 0),), (0,)),
        'zero-false': (3, ((0, 0, 0),), (-1,)),
        'empty-repeated': (0, ((), ()), (0, -1)),
        'wide': (2, ((2**127, -2**126),), (2**125,)),
    })
    return result


def dimensions(p):
    v = p.parameters
    return (p.matrix, p.rhs, v['n'], v['m'], v['nnz'], v['b_A'], v['b_rhs'], v['integer_payload_bits'])


def emitted_dimensions(row):
    return (tuple(map(tuple, row['matrix'])), tuple(row['rhs']), row['variables'], row['rows'],
        row['nonzeros'], row['coefficient_bits'], row['rhs_bits'], row['payload'])


def bits(n, u):
    return tuple(bool(u & (1 << i)) for i in range(n))


def check_fixtures(output):
    lines = output.splitlines()
    expected_subsets = {(n, m, k, domain, compact) for n, m in graphs() for k in thresholds(n)
        for domain in KINDS for compact in (False, True)}
    expected_linear = linear_cases()
    if Counter(json.loads(line)['kind'] for line in lines) != dict(
            subset_ilp=len(expected_subsets), linear=len(expected_linear), guards=1):
        raise AssertionError('ILP fixture profile inventory incomplete')
    seen, linear_seen, costs, counts = set(), set(), {}, {}
    source_values = target_values = source_models = target_models = encodes = decodes = 0
    generic_values = generic_models = positive = negative = 0
    modes = Counter()
    guard_seen = False
    linear_models = {}
    for line in lines:
        row = json.loads(line)
        if row['kind'] == 'subset_ilp':
            n, mask, k, domain, compact = (row[z] for z in ('n', 'mask', 'bound', 'domain', 'compact'))
            key = n, mask, k, domain, compact
            if key in seen or type(compact) is not bool:
                raise AssertionError('duplicate or invalid ILP reduction profile')
            seen.add(key)
            edges = tuple(e for i, e in enumerate(_positions(n, False)) if mask & (1 << i))
            p = VertexSubset(Graph(n, edges, False), k, domain)
            r = subset_to_ilp(p, compact=compact, encoding='identity')
            q = r.target
            if emitted_dimensions(row) != dimensions(q):
                raise AssertionError('actual ILP matrix or exact size vector differs')
            cover = domain == 'vertex-cover'
            conflicts = n*(n-1)//2-len(edges) if domain == 'clique' else len(edges)
            mode = 'reference'
            keep = True
            if compact:
                if (cover and k < 0) or (not cover and k > n):
                    mode, keep = 'false', False
                elif (cover and k == 0) or (not cover and k == n):
                    mode, keep = ('false' if conflicts else 'unique'), False
                else:
                    mode, keep = 'rows', (k < n if cover else k > 0)
            if (row['mode'], row['cardinality']) != (mode, keep):
                raise AssertionError('compaction or vacuous-row classification differs')
            modes[mode] += 1
            originals, targets = set(brute_witnesses(p)), set(brute_witnesses(q))
            if set(ilp_models(q)) != targets:
                raise AssertionError('native signed ILP solver differs from exhaustive dot products')
            audit_witnesses(r, originals, targets)
            if [v['u'] for v in row['sources']] != list(range(2**n)):
                raise AssertionError('source subset valuation inventory incomplete')
            if [v['u'] for v in row['targets']] != list(range(2**q.nvars)):
                raise AssertionError('target ILP valuation inventory incomplete')
            found_source, found_target = set(), set()
            for value in row['sources']:
                w = bits(n, value['u'])
                if tuple(value['bits']) != w or value['accepted'] != (w in originals):
                    raise AssertionError('source subset acceptance differs')
                if w in originals:
                    if (tuple(value['image']), tuple(value['source_back'])) != (r.encode(w), w):
                        raise AssertionError('compact/reference source inverse differs')
                    found_source.add(w)
                    encodes += 1
                    source_models += 1
                elif any(name in value for name in ('image', 'source_back')):
                    raise AssertionError('invalid source claimed a counted image')
                source_values += 1
            for value in row['targets']:
                w = bits(q.nvars, value['u'])
                if tuple(value['bits']) != w or value['accepted'] != (w in targets):
                    raise AssertionError('ordinary target dot-product acceptance differs')
                if w in targets:
                    if (tuple(value['decoded']), tuple(value['target_back'])) != (r.decode(w), w):
                        raise AssertionError('compact/reference target inverse differs')
                    found_target.add(w)
                    decodes += 1
                    target_models += 1
                elif any(name in value for name in ('decoded', 'target_back')):
                    raise AssertionError('invalid target claimed a counted inverse')
                target_values += 1
            if (found_source, found_target) != (originals, targets):
                raise AssertionError('ordinary model inventory incomplete')
            positive += bool(originals)
            negative += not originals
            costs[key] = tuple(q.parameters[z] for z in ('n', 'm', 'nnz', 'b_A', 'b_rhs', 'integer_payload_bits'))
            counts[key] = len(originals)
        elif row['kind'] == 'linear':
            name = row['name']
            if name not in expected_linear or name in linear_seen:
                raise AssertionError('unknown or duplicate linear profile')
            linear_seen.add(name)
            n, matrix, rhs = expected_linear[name]
            model = BinaryILP(n, matrix, rhs, signed_bits(z for r in matrix for z in r), signed_bits(rhs))
            if emitted_dimensions(row) != dimensions(model):
                raise AssertionError('generic dense data or minimum signed field widths differ')
            expected = set(brute_witnesses(model))
            if set(ilp_models(model)) != expected:
                raise AssertionError('generic native ILP count differs')
            if [v['u'] for v in row['values']] != list(range(2**n)):
                raise AssertionError('generic linear world inventory incomplete')
            for value in row['values']:
                w = bits(n, value['u'])
                if tuple(value['bits']) != w or value['accepted'] != (w in expected):
                    raise AssertionError('generic integer dot-product evaluation differs')
                generic_values += 1
                generic_models += w in expected
            linear_models[name] = expected
        elif row['kind'] == 'guards':
            if guard_seen or (row['duplicate_sum'], row['alias_dot'], row['alias_support'], row['zero_support']) != (2, 1, 1, 0):
                raise AssertionError('sparse-row precondition controls differ')
            guard_seen = True
    if seen != expected_subsets or linear_seen != set(expected_linear) or not guard_seen:
        raise AssertionError('full ILP profile key inventory incomplete')
    if len(linear_models['single/1/3/4']) != 1 or len(linear_models['free/1']) != 2:
        raise AssertionError('nonvacuous deletion must change the model count')
    savings = positive_savings = 0
    for key, vector in costs.items():
        if key[-1]:
            raw = costs[(*key[:-1], False)]
            if any(x > y for x, y in zip(vector, raw)):
                raise AssertionError('compact output cannot exceed its raw reference')
            strict = any(x < y for x, y in zip(vector, raw))
            savings += strict
            positive_savings += strict and counts[key] > 0
    if not savings or not positive_savings:
        raise AssertionError('size savings require positive source cases too')
    return dict(profiles=len(seen), source_valuations=source_values, target_valuations=target_values,
        source_models=source_models, target_models=target_models, source_images=encodes, target_inverses=decodes,
        positive_profiles=positive, negative_profiles=negative, modes=dict(modes),
        strictly_smaller_profiles=savings, positive_size_savings=positive_savings,
        linear_profiles=len(linear_seen), linear_valuations=generic_values, linear_models=generic_models,
        sparse_guard_profiles=3, nonvacuous_deletion_counterexample=True)


def check_guard_rejections(output):
    from fixture_guards import reject_corruptions
    normal = lambda r: r['kind'] == 'subset_ilp' and (r['n'], r['mask'], r['bound'], r['domain'], r['compact']) == (
        3, 1, 1, 'independent-set', True)
    unique = lambda r: r['kind'] == 'subset_ilp' and (r['n'], r['mask'], r['bound'], r['domain'], r['compact']) == (
        3, 0, 0, 'vertex-cover', True)
    false = lambda r: r['kind'] == 'subset_ilp' and (r['n'], r['mask'], r['bound'], r['domain'], r['compact']) == (
        3, 1, 0, 'vertex-cover', True)
    loose = lambda r: r['kind'] == 'subset_ilp' and (r['n'], r['mask'], r['bound'], r['domain'], r['compact']) == (
        3, 1, 3, 'vertex-cover', True)
    empty = lambda r: r['kind'] == 'subset_ilp' and (r['n'], r['mask'], r['bound'], r['domain'], r['compact']) == (
        0, 0, 0, 'vertex-cover', True)
    wide = lambda r: r['kind'] == 'linear' and r['name'] == 'wide'
    free = lambda r: r['kind'] == 'linear' and r['name'] == 'free/1'
    guards = lambda r: r['kind'] == 'guards'

    def bad_encode(r):
        v = next(v for v in r['sources'] if v['accepted'])
        v['image'][0] = not v['image'][0]

    def bad_decode(r):
        next(v for v in r['targets'] if v['accepted'])['decoded'][0] = True

    baseline = set(output.splitlines())

    def check_mutant(changed):
        lines = changed.splitlines()
        return check_fixtures('\n'.join([x for x in lines if x not in baseline]+[x for x in lines if x in baseline]))

    return reject_corruptions(output, check_mutant, [
        ('wrong-pair-row-coefficient', normal, lambda r: r['matrix'][0].__setitem__(0, -1)),
        ('wrong-integer-nonzero-count', normal, lambda r: r.update(nonzeros=0)),
        ('wrong-ILP-source-encoder', normal, bad_encode),
        ('wrong-canonical-source-reconstruction', unique, bad_decode),
        ('false-empty-row-made-true', false, lambda r: r['rhs'].__setitem__(0, 0)),
        ('vacuous-row-retention-flag', loose, lambda r: r.update(cardinality=True)),
        ('nonminimal-negative-coefficient-width', loose, lambda r: r.update(coefficient_bits=2)),
        ('omitted-ILP-target-world', normal, lambda r: r['targets'].pop()),
        ('omitted-zero-variable-profile', empty, None),
        ('wide-coefficient-signed-width-off-by-one', wide, lambda r: r.update(coefficient_bits=128)),
        ('wide-coefficient-sign-flipped', wide, lambda r: r['matrix'][0].__setitem__(0, -2**127)),
        ('free-Boolean-model-deleted', free, lambda r: r['values'][1].update(accepted=False)),
        ('duplicate-index-singleton-sum', guards, lambda r: r.update(duplicate_sum=1)),
        ('aliased-pair-support-two', guards, lambda r: r.update(alias_support=2)),
        ('zero-coefficient-support-two', guards, lambda r: r.update(zero_support=2))])
