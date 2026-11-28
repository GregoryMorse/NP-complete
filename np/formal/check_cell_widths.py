"""Independent complete small-world checks for counted projection and width clients."""
import copy
import json
from collections import Counter

from np.testing.cell_widths import (BOUNDARY, LAYOUTS, bits, cell, cell_image, cell_keys, code,
    codec_cases, holds, normalized_formula, relation, transport_cases, transport_key, transport_shape)
from np.research.majority_closure.verify import finite_check, reject_corruptions as obstruction_guards


TRANSPORT = {transport_key(c): c for c in transport_cases()}
CODECS = set(codec_cases())
COUNTERS = dict(half=(4, [0, 5, 6]), full=(5, [0, 9, 10]), xor=(3, [0, 5, 6]),
                **{'and': (3, [1, 2, 7]), 'or': (3, [0, 5, 6])})
SAMPLE_TRANSPORT = {(0, 0, 'none', False), (0, 1, 'none', False),
                    (2, 0, 'first', True), (2, 1, 'first', True), (2, 2, 'identity', True)}
SAMPLE_CODECS = {('prefix', 0, 0, 0), ('wide', 129, 7, 0), ('wide', 129, 7, 2**129),
                ('half', 4, 5, 0), ('half', 4, 5, 1), ('full', 5, 4, 0), ('full', 5, 4, 1)}


def integer(value):
    if type(value) is not int or value < 0:
        raise AssertionError('strict nonnegative integer required')
    return value


def boolean(value):
    if type(value) is not bool:
        raise AssertionError('strict Boolean required')
    return value


def word(value, n):
    if not isinstance(value, list) or len(value) != n:
        raise AssertionError('complete Boolean word required')
    return tuple(boolean(b) for b in value)


def clauses(value, expected):
    if not isinstance(value, list) or any(not isinstance(row, list) or any(type(l) is not int for l in row) for row in value):
        raise AssertionError('raw integer clause rows required')
    if tuple(map(tuple, value)) != expected:
        raise AssertionError('actual ordered raw clauses disagree')


def tag(value, division):
    if division:
        return boolean(value)
    if value is not None:
        raise AssertionError('exact source must explicitly have no tag')
    return None


def boundary_source(value, b, division):
    if not isinstance(value, dict) or set(value) != {'bits', 'tag'}:
        raise AssertionError('typed boundary/tag source required')
    return word(value['bits'], b), tag(value['tag'], division)


def coded_source(value, n, division):
    if not isinstance(value, dict) or set(value) != {'u', 'tag'}:
        raise AssertionError('typed original-world/tag source required')
    u = integer(value['u'])
    if u >= 2**n:
        raise AssertionError('original world outside declared domain')
    return u, tag(value['tag'], division)


def cell_key(r):
    return r['kind'], r['layout'], boolean(r['division'])


def check_cell(r):
    kind, layout, division = cell_key(r)
    if (kind, layout, division) not in cell_keys():
        raise AssertionError('unknown cell construction')
    spec = cell(kind, layout, division)
    n, b = spec['n'], BOUNDARY[kind]
    if integer(r['boundary_n']) != b or integer(r['target_n']) != n or integer(r['factor']) != spec['factor']:
        raise AssertionError('cell dimension or multiplier disagrees')
    if tuple(integer(i) for i in r['ports']) != spec['ports']:
        raise AssertionError('retained actual cell ports disagree')
    clauses(r['clauses'], spec['rows'])
    if tuple(integer(r[k]) for k in ('M', 'L', 'K')) != (len(spec['rows']), sum(map(len, spec['rows'])), 3):
        raise AssertionError('cell size or matching maximum width disagrees')
    valid = {bits(b, u) for u in range(2**b) if relation(kind, bits(b, u))}
    models = {bits(n, u) for u in range(2**n) if holds(spec['rows'], bits(n, u))}
    fiber = Counter(tuple(w[i] for i in spec['ports']) for w in models)
    if [integer(v['u']) for v in r['forward']] != list(range(2**b)):
        raise AssertionError('every valid and invalid boundary must be checked')
    for v in r['forward']:
        w = bits(b, v['u'])
        if boolean(v['accepted']) != (w in valid) or integer(v['fiber']) != fiber[w]:
            raise AssertionError('cell relation or actual boundary fiber disagrees')
        if fiber[w] != (spec['factor'] if w in valid else 0):
            raise AssertionError('invalid boundary admitted or wrong uniform count')
    wanted = {(w, t) for w in valid for t in ((False, True) if division else (None,))}
    seen, images = set(), set()
    for v in r['sources']:
        source = boundary_source(v['source'], b, division)
        if source not in wanted or source in seen:
            raise AssertionError('complete unique valid source/tag inventory required')
        image = word(v['image'], n)
        if image != cell_image(kind, layout, *source) or image not in models:
            raise AssertionError('actual cell source encoder disagrees')
        if boundary_source(v['source_back'], b, division) != source:
            raise AssertionError('cell source inverse failed')
        seen.add(source)
        images.add(image)
    if seen != wanted or images != models:
        raise AssertionError('cell omitted a source/tag or target model')
    if [integer(v['u']) for v in r['targets']] != list(range(2**n)):
        raise AssertionError('complete cell target truth table required')
    target_inverses = 0
    for v in r['targets']:
        w = bits(n, v['u'])
        good = w in models
        if boolean(v['accepted']) != good:
            raise AssertionError('cell target truth disagrees')
        if good:
            expected = tuple(w[i] for i in spec['ports']), w[-1] if division else None
            if boundary_source(v['decoded'], b, division) != expected or word(v['target_back'], n) != w:
                raise AssertionError('cell target decoder or inverse failed')
            target_inverses += 1
        elif 'decoded' in v or 'target_back' in v:
            raise AssertionError('invalid cell target cannot claim an inverse')
    return dict(profiles=1, source_valuations=2**b, target_valuations=2**n,
                source_inverses=len(seen), target_inverses=target_inverses, native_models=len(models),
                invalid_fibers=2**b-len(valid)), len(models)


def transport_record_key(r):
    return integer(r['original_n']), integer(r['mask']), r['mode'], boolean(r['reverse']), boolean(r['division'])


def check_transport(r):
    key = transport_record_key(r)
    if key not in TRANSPORT:
        raise AssertionError('unknown normalized formula/port/permutation inventory')
    c = TRANSPORT[key]
    n, division = c['n'], c['division']
    original, target_rows, ports, permutation = transport_shape(c)
    N, b, factor = n+int(division), len(ports), 2 if division else 1
    if (integer(r['boundary_n']), integer(r['target_n']), integer(r['factor'])) != (b, N, factor):
        raise AssertionError('transport dimensions or count multiplier disagree')
    if tuple(integer(i) for i in r['ports']) != ports:
        raise AssertionError('transport must retain the renamed actual coordinates')
    clauses(r['original_clauses'], original)
    clauses(r['clauses'], target_rows)
    originals = {u for u in range(2**n) if holds(original, bits(n, u))}
    targets = {u for u in range(2**N) if holds(target_rows, bits(N, u))}
    old_fibers = Counter(code(tuple(bits(n, u)[i] for i in c['ports'])) for u in originals)
    new_fibers = Counter(code(tuple(bits(N, u)[i] for i in ports)) for u in targets)
    if [integer(v['u']) for v in r['forward']] != list(range(2**n)):
        raise AssertionError('all original worlds required, including empty domain')
    for v in r['forward']:
        if boolean(v['accepted']) != (v['u'] in originals):
            raise AssertionError('original formula truth disagrees')
    if [integer(v['u']) for v in r['fibers']] != list(range(2**b)):
        raise AssertionError('complete boundary fiber inventory required')
    for v in r['fibers']:
        u = v['u']
        if (integer(v['original']), integer(v['target'])) != (old_fibers[u], new_fibers[u]):
            raise AssertionError('actual transport boundary counts disagree')
        if new_fibers[u] != factor*old_fibers[u]:
            raise AssertionError('transport changed an actual boundary fiber')
    wanted = {(u, t) for u in originals for t in ((False, True) if division else (None,))}
    seen, images = set(), set()
    for v in r['sources']:
        source = coded_source(v['source'], n, division)
        if source not in wanted or source in seen:
            raise AssertionError('complete unique transport source/tag inventory required')
        u, t = source
        old = bits(n, u)
        transformed = [False]*n
        for i in range(n):
            transformed[permutation[i]] = old[i]
        expected = code(tuple(transformed) + (() if t is None else (t,)))
        if integer(v['boundary']) != code(tuple(old[i] for i in c['ports'])) or integer(v['image']) != expected:
            raise AssertionError('actual transport source encoder or retained boundary disagrees')
        if coded_source(v['source_back'], n, division) != source:
            raise AssertionError('transport source inverse failed')
        seen.add(source)
        images.add(expected)
    if seen != wanted or images != targets:
        raise AssertionError('transport omitted an original model/tag or target model')
    if [integer(v['u']) for v in r['targets']] != list(range(2**N)):
        raise AssertionError('complete transport target truth table required')
    target_inverses = 0
    for v in r['targets']:
        u = v['u']
        w = bits(N, u)
        if boolean(v['accepted']) != (u in targets) or integer(v['boundary']) != code(tuple(w[i] for i in ports)):
            raise AssertionError('transport target truth or projected boundary disagrees')
        if u in targets:
            expected = code(tuple(w[permutation[i]] for i in range(n))), w[-1] if division else None
            if coded_source(v['decoded'], n, division) != expected or integer(v['target_back']) != u:
                raise AssertionError('transport target decoder or inverse failed')
            target_inverses += 1
        elif 'decoded' in v or 'target_back' in v:
            raise AssertionError('invalid transport target cannot claim an inverse')
    return dict(profiles=1, source_valuations=2**n, target_valuations=2**N, boundary_fibers=2**b,
                source_inverses=len(seen), target_inverses=target_inverses, native_models=len(targets),
                zero_dimension_profiles=int(n == 0), aliased_port_profiles=int(c['mode'] == 'first'))


def check_codec(r):
    key = r['kind'], integer(r['b']), integer(r['h']), integer(r['u'])
    if key not in CODECS:
        raise AssertionError('unknown codec scope or inventory')
    kind, b, _, u = key
    expected = u % (2**b)
    if integer(r['code']) != expected or word(r['bits'], b) != bits(b, u):
        raise AssertionError('actual prefix code or selected coordinates disagree')
    if kind in ('half', 'full'):
        truth = relation(kind, bits(b, u))
        if boolean(r['wanted']) != truth or boolean(r['accepted']) != truth:
            raise AssertionError('actual catalogue wanted predicate differs from ordinary relation')
    elif 'wanted' in r or 'accepted' in r:
        raise AssertionError('generic prefix codecs do not assert an adder relation')
    return dict(profiles=1, complete_prefix_profiles=int(kind == 'prefix'),
                sampled_wide_profiles=int(kind == 'wide'), adder_codec_profiles=int(kind in ('half', 'full')),
                zero_boundary_profiles=int(b == 0))


def inventory(seen, expected):
    if len(seen) != len(set(seen)) or set(seen) != expected:
        raise AssertionError('complete unique fixture inventory required')


def add(total, stats):
    total.update(stats)


def check_fixtures(output):
    counts, totals = {}, {name: Counter() for name in ('cells', 'transport', 'codecs')}
    seen = {name: [] for name in totals}
    counters = []
    for line in output.splitlines():
        r = json.loads(line)
        kind = r['record']
        if kind == 'counter':
            counters.append(r)
        elif kind == 'cell':
            stats, models = check_cell(r)
            key = cell_key(r)
            seen['cells'].append(key)
            counts['cell', key] = models
            add(totals['cells'], stats)
        elif kind == 'transport':
            stats = check_transport(r)
            key = transport_record_key(r)
            seen['transport'].append(key)
            counts['transport', key] = stats['native_models']
            add(totals['transport'], stats)
        elif kind == 'codec':
            seen['codecs'].append((r['kind'], r['b'], r['h'], r['u']))
            add(totals['codecs'], check_codec(r))
        else:
            raise AssertionError('unknown fixture record kind')
    inventory(seen['cells'], cell_keys())
    inventory(seen['transport'], set(TRANSPORT))
    inventory(seen['codecs'], CODECS)
    obstruction = finite_check('\n'.join(json.dumps(r) for r in counters))
    positive = zero = 0
    for kind, layout in LAYOUTS:
        exact, strict = (counts['cell', (kind, layout, d)] for d in (False, True))
        if not exact or strict != 2*exact:
            raise AssertionError('same-source strict cell must have exactly twice the positive exact count')
    for key in TRANSPORT:
        if key[-1]:
            continue
        exact, strict = counts['transport', key], counts['transport', (*key[:-1], True)]
        if strict != 2*exact:
            raise AssertionError('same-source strict transport count recovery failed')
        positive += exact > 0
        zero += exact == 0
    totals['cells']['positive_strict_pairs'] = len(LAYOUTS)
    totals['transport'].update(positive_strict_pairs=positive, zero_strict_pairs=zero,
                               normalized_formulas=sum(2**(3**n) for n in range(3)))
    return dict(obstruction=obstruction, **{name: dict(v) for name, v in totals.items()})


def sample_records(output):
    result = dict(schema_version=1, counters=[], cells=[], transport=[], codecs=[])
    for line in output.splitlines():
        r = json.loads(line)
        if r['record'] == 'counter':
            result['counters'].append(r)
        elif r['record'] == 'cell':
            result['cells'].append(r)
        elif r['record'] == 'transport':
            key = transport_record_key(r)
            if key[:4] in SAMPLE_TRANSPORT:
                result['transport'].append(r)
        else:
            if (r['kind'], r['b'], r['h'], r['u']) in SAMPLE_CODECS:
                result['codecs'].append(r)
    return result


def reject_corruptions(examples):
    cell_exact = next(r for r in examples['cells'] if cell_key(r) == ('full', 'native', False))
    cell_strict = next(r for r in examples['cells'] if cell_key(r) == ('full', 'native', True))
    catalogue = next(r for r in examples['cells'] if cell_key(r) == ('full', 'catalogue', False))
    transport = next(r for r in examples['transport'] if transport_record_key(r) == (2, 2, 'identity', True, False))
    padded = next(r for r in examples['transport'] if transport_record_key(r) == (2, 0, 'first', True, True))
    empty = next(r for r in examples['transport'] if transport_record_key(r) == (0, 0, 'none', False, False))
    wide = next(r for r in examples['codecs'] if r['kind'] == 'wide' and r['u'] == 2**129)
    adder = next(r for r in examples['codecs'] if r['kind'] == 'full' and r['u'] == 0)
    positive_target = next(i for i, v in enumerate(cell_exact['targets']) if v['accepted'])
    transport_target = next(i for i, v in enumerate(transport['targets']) if v['accepted'])
    edits = [
        ('wrong-retained-full-adder-port', catalogue, check_cell, lambda r: r['ports'].__setitem__(3, 5)),
        ('wrong-raw-cell-sign', cell_exact, check_cell, lambda r: r['clauses'][0].__setitem__(0, -r['clauses'][0][0])),
        ('forged-cell-width', cell_exact, check_cell, lambda r: r.__setitem__('K', 2)),
        ('missing-invalid-cell-boundary', cell_exact, check_cell, lambda r: r['forward'].pop()),
        ('wrong-cell-fiber', cell_exact, check_cell, lambda r: r['forward'][0].__setitem__('fiber', 0)),
        ('wrong-cell-source-image', cell_exact, check_cell, lambda r: r['sources'][0]['image'].__setitem__(0, not r['sources'][0]['image'][0])),
        ('wrong-cell-source-inverse', cell_exact, check_cell, lambda r: r['sources'][0]['source_back']['bits'].__setitem__(0, True)),
        ('wrong-cell-target-inverse', cell_exact, check_cell, lambda r: r['targets'][positive_target]['target_back'].__setitem__(0, True)),
        ('omitted-cell-target-world', cell_exact, check_cell, lambda r: r['targets'].pop()),
        ('forged-cell-factor', cell_strict, check_cell, lambda r: r.__setitem__('factor', 1)),
        ('missing-strict-cell-tag', cell_strict, check_cell, lambda r: r.__setitem__('sources', [v for v in r['sources'] if not v['source']['tag']])),
        ('untyped-cell-tag', cell_strict, check_cell, lambda r: r['sources'][0]['source'].__setitem__('tag', None)),
        ('wrong-reindexed-port', transport, lambda r: check_transport(r), lambda r: r['ports'].__setitem__(0, 0)),
        ('wrong-reindexed-clause', transport, lambda r: check_transport(r), lambda r: r['clauses'][0].__setitem__(0, -r['clauses'][0][0])),
        ('wrong-transport-source-map', transport, lambda r: check_transport(r), lambda r: r['sources'][0].__setitem__('image', r['sources'][0]['image'] ^ 1)),
        ('wrong-transport-source-inverse', transport, lambda r: check_transport(r), lambda r: r['sources'][0]['source_back'].__setitem__('u', r['sources'][0]['source_back']['u'] ^ 1)),
        ('wrong-transport-target-inverse', transport, check_transport, lambda r: r['targets'][transport_target].__setitem__('target_back', r['targets'][transport_target]['target_back'] ^ 1)),
        ('wrong-transport-target-decoder', transport, check_transport, lambda r: r['targets'][transport_target]['decoded'].__setitem__('u', r['targets'][transport_target]['decoded']['u'] ^ 1)),
        ('forged-transport-target-truth', transport, check_transport, lambda r: r['targets'][0].__setitem__('accepted', not r['targets'][0]['accepted'])),
        ('missing-transport-target-world', transport, check_transport, lambda r: r['targets'].pop()),
        ('omitted-padding-tag', padded, check_transport, lambda r: r.__setitem__('sources', [v for v in r['sources'] if not v['source']['tag']])),
        ('wrong-padded-target-boundary', padded, check_transport, lambda r: r['targets'][0].__setitem__('boundary', 1)),
        ('untyped-fiber-boundary', padded, check_transport, lambda r: r['fibers'][0].__setitem__('u', False)),
        ('wrong-actual-boundary-fiber', padded, lambda r: check_transport(r), lambda r: r['fibers'][0].__setitem__('target', 0)),
        ('missing-aliased-boundary', padded, lambda r: check_transport(r), lambda r: r['fibers'].pop()),
        ('missing-zero-dimensional-witness', empty, lambda r: check_transport(r), lambda r: r['sources'].pop()),
        ('untyped-original-world', transport, lambda r: check_transport(r), lambda r: r['sources'][0]['source'].__setitem__('u', False)),
        ('wrong-wide-prefix-code', wide, check_codec, lambda r: r.__setitem__('code', 1)),
        ('wrong-wide-prefix-bit', wide, check_codec, lambda r: r['bits'].__setitem__(0, True)),
        ('wrong-catalogue-wanted-relation', adder, check_codec, lambda r: r.__setitem__('wanted', False)),
        ('forged-wide-complete-scope', wide, check_codec, lambda r: r.__setitem__('kind', 'prefix')),
    ]
    rejected = []
    for name, original, check, mutate in edits:
        changed = copy.deepcopy(original)
        before = json.dumps(changed)
        mutate(changed)
        if before == json.dumps(changed):
            raise AssertionError('no-op deliberate corruption: '+name)
        try:
            check(changed)
        except (AssertionError, KeyError, IndexError, TypeError, ValueError):
            rejected.append(name)
        else:
            raise AssertionError('accepted deliberate corruption: '+name)
    rejected += obstruction_guards('\n'.join(json.dumps(r) for r in examples['counters']))
    for name, expected in [('cell', cell_keys()), ('transport', set(TRANSPORT)), ('codec', CODECS)]:
        good = list(expected)
        inventory(good, expected)
        for suffix, bad in [('missing', good[1:]), ('duplicate', good+[good[0]])]:
            try:
                inventory(bad, expected)
            except AssertionError:
                rejected.append(name+'-inventory-'+suffix)
            else:
                raise AssertionError('accepted fixture inventory corruption')
    return rejected


def check_examples(examples):
    if type(examples.get('schema_version')) is not int or examples['schema_version'] != 1:
        raise AssertionError('unknown example schema')
    finite_check('\n'.join(json.dumps(r) for r in examples['counters']))
    inventory([cell_key(r) for r in examples['cells']], cell_keys())
    inventory([transport_record_key(r) for r in examples['transport']],
              {(*key, division) for key in SAMPLE_TRANSPORT for division in (False, True)})
    inventory([(r['kind'], r['b'], r['h'], r['u']) for r in examples['codecs']], SAMPLE_CODECS)
    for r in examples['cells']:
        check_cell(r)
    for r in examples['transport']:
        check_transport(r)
    for r in examples['codecs']:
        check_codec(r)
    if len(examples['transport']) != 10 or len(examples['codecs']) != 7:
        raise AssertionError('missing selected transport or wide-codec regression examples')
    return reject_corruptions(examples)
