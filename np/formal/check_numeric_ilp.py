"""Independent complete-world check of the typed numeric bridge fixtures."""
import copy
from itertools import product
import json

from np.testing.numeric_ilp import cases, native, parameters, truth

INVENTORY = {c['id']: c for c in cases()}


def strict_equal(actual, expected):
    if type(actual) is not type(expected):
        raise AssertionError('JSON type differs')
    if isinstance(expected, dict):
        if set(actual) != set(expected):
            raise AssertionError('Object fields differ')
        for key in expected:
            strict_equal(actual[key], expected[key])
    elif isinstance(expected, list):
        if len(actual) != len(expected):
            raise AssertionError('Array length differs')
        for a, b in zip(actual, expected):
            strict_equal(a, b)
    elif actual != expected:
        raise AssertionError('Value differs')


def word(value, n):
    if type(value) is not list or len(value) != n or any(type(b) is not bool for b in value):
        raise AssertionError('Complete Boolean word required')
    return tuple(value)


def check_record(row):
    if set(row) != {'case', 'route', 'parameters', 'forward', 'sources', 'targets'}:
        raise AssertionError('Unexpected numeric record schema')
    identifier = row['case']['id']
    if identifier not in INVENTORY:
        raise AssertionError('Unknown numeric case')
    c = INVENTORY[identifier]
    strict_equal(row['case'], c)
    route = row['route']
    if route not in ('ilp', 'knapsack') or (route == 'knapsack' and c['kind'] != 'sum'):
        raise AssertionError('Unknown direct numeric route')
    strict_equal(row['parameters'], parameters(c, route))
    p, r = native(c, route)
    n = len(c['upper'])
    worlds = [tuple(bool(u >> i & 1) for i in range(n)) for u in range(2**n)]
    if len(row['forward']) != len(worlds) or len(row['targets']) != len(worlds):
        raise AssertionError('Every original and target world is required')
    accepted = set()
    for u, (bits, observed) in enumerate(zip(worlds, row['forward'])):
        good = truth(c, bits)
        strict_equal(observed, dict(u=u, accepted=good))
        if p.accepts(bits) is not good:
            raise AssertionError('Source truth differs from the independent integer sum')
        if good:
            accepted.add(bits)
    images = set()
    for item in row['sources']:
        if set(item) != {'source', 'image', 'source_back'}:
            raise AssertionError('Incomplete source inverse record')
        source, image, back = (word(item[k], n) for k in ('source', 'image', 'source_back'))
        if source in images or source not in accepted or image != r.encode(source) or back != source:
            raise AssertionError('Wrong source map, inverse, validity or duplicate')
        if r.decode(image) != source or not r.target.accepts(image):
            raise AssertionError('Native source inverse or target validity differs')
        images.add(source)
    if images != accepted:
        raise AssertionError('Missing ordinary source models')
    target_models = set()
    for u, (bits, item) in enumerate(zip(worlds, row['targets'])):
        good = r.target.accepts(bits)
        expected = dict(u=u, accepted=good)
        if good:
            expected.update(decoded=list(r.decode(bits)), target_back=list(r.encode(r.decode(bits))))
            target_models.add(bits)
        strict_equal(item, expected)
        if good and (r.decode(bits) not in accepted or r.encode(r.decode(bits)) != bits):
            raise AssertionError('Native target inverse differs')
    if target_models != accepted:
        raise AssertionError('Exact ordinary model sets differ')
    return dict(profiles=1, source_valuations=len(worlds), target_valuations=len(worlds),
                source_inverses=len(accepted), target_inverses=len(target_models),
                positive_profiles=int(bool(accepted)), zero_profiles=int(not accepted),
                zero_variable_profiles=int(n == 0),
                zero_item_profiles=int(any(a == 0 for a in c['upper'])),
                padded_profiles=int(c['label'] == 'padded-input-fields'),
                wide_profiles=int(c['label'] == 'wide-power-boundary'))


def check_fixtures(output):
    stats, seen = {}, set()
    for line in output.splitlines():
        if not line.strip():
            continue
        row = json.loads(line)
        key = row['case']['id'], row['route']
        if key in seen:
            raise AssertionError('Repeated numeric profile')
        seen.add(key)
        for name, value in check_record(row).items():
            stats[name] = stats.get(name, 0) + value
    expected = {(c['id'], route) for c in INVENTORY.values()
                for route in (('ilp', 'knapsack') if c['kind'] == 'sum' else ('ilp',))}
    if seen != expected:
        raise AssertionError('Incomplete numeric bridge inventory')
    stats['cases'] = len(INVENTORY)
    return stats


def sample_records(output):
    result, seen = [], set()
    for line in output.splitlines():
        if not line.strip():
            continue
        row = json.loads(line)
        c = row['case']
        key = c['kind'], row['route'], bool(row['sources']), c['label'], len(c['upper']) == 0
        if key not in seen:
            seen.add(key)
            result.append(row)
    return result


def reject_corruptions(examples):
    ilp = next(r for r in examples if r['route'] == 'ilp' and len(r['sources']) >= 2)
    knapsack = next(r for r in examples if r['route'] == 'knapsack' and r['sources'])
    negative = next(r for r in examples if not r['sources'])
    mutations = []

    def add(name, original, mutate):
        row = copy.deepcopy(original)
        mutate(row)
        mutations.append((name, row))

    add('wrong-row-sign', ilp, lambda r: r['parameters']['matrix'][1].__setitem__(0, 7))
    add('wrong-rhs', ilp, lambda r: r['parameters']['rhs'].__setitem__(0, 7))
    for field in ('n', 'coefficient_bits', 'rhs_bits', 'nonzeros', 'payload_bits'):
        add('wrong-' + field, ilp, lambda r, field=field: r['parameters'].__setitem__(field, r['parameters'][field] + 1))
    add('missing-row', ilp, lambda r: r['parameters']['matrix'].pop())
    add('wrong-knapsack-field', knapsack, lambda r: r['parameters']['bits'].__setitem__(0, 99))
    add('wrong-knapsack-goal', knapsack, lambda r: r['parameters'].__setitem__('goal', r['parameters']['goal'] + 1))
    add('wrong-source-width', ilp, lambda r: r['case']['bits'].__setitem__(0, 99))
    add('wrong-case', ilp, lambda r: r['case'].__setitem__('kind', 'invented'))
    add('missing-source-world', ilp, lambda r: r['forward'].pop())
    add('missing-target-world', ilp, lambda r: r['targets'].pop())
    add('missing-source-model', ilp, lambda r: r['sources'].pop())
    add('duplicate-source-model', ilp, lambda r: r['sources'].append(copy.deepcopy(r['sources'][0])))
    add('wrong-source-image', ilp, lambda r: r['sources'][0]['image'].__setitem__(0, not r['sources'][0]['image'][0]))
    add('wrong-source-inverse', ilp, lambda r: r['sources'][0]['source_back'].__setitem__(0, not r['sources'][0]['source_back'][0]))
    add('integer-as-boolean', ilp, lambda r: r['sources'][0]['image'].__setitem__(0, 0))
    add('wrong-forward-truth', ilp, lambda r: r['forward'][0].__setitem__('accepted', not r['forward'][0]['accepted']))
    add('invented-positive', negative, lambda r: r['targets'][0].__setitem__('accepted', True))
    positive_target = next(i for i, t in enumerate(ilp['targets']) if t['accepted'])
    add('wrong-target-inverse', ilp, lambda r: r['targets'][positive_target]['target_back'].__setitem__(0, not r['targets'][positive_target]['target_back'][0]))
    add('wrong-target-decoder', ilp, lambda r: r['targets'][positive_target]['decoded'].__setitem__(0, not r['targets'][positive_target]['decoded'][0]))
    rejected = []
    for name, row in mutations:
        try:
            check_record(row)
        except (AssertionError, KeyError, TypeError, ValueError, IndexError):
            rejected.append(name)
        else:
            raise AssertionError('Accepted deliberate corruption: ' + name)
    return rejected
