"""Independent ordinary-model checks for half adders and functional programs."""
import copy
from itertools import product
import json

from np.formal.check_catalogues import check_catalogues
from np.model import CNF
from np.optimality.spec import CNFSpec
from np.testing.functional_blocks import programs, constraints, cost, interpret, native


def word(value, n):
    if not isinstance(value, list) or len(value) != n or any(type(b) is not bool for b in value):
        raise AssertionError('complete strictly Boolean assignment required')
    return tuple(value)


def source(value, n, division):
    bits = word(value['bits'], n)
    tag = value['tag']
    if (division and type(tag) is not bool) or (not division and tag is not None):
        raise AssertionError('explicit exact/division tag required')
    return bits, tag


def literal_rows(value, n):
    if not isinstance(value, list) or any(not isinstance(row, list) or any(
            type(lit) is not int or not 1 <= abs(lit) <= n for lit in row) for row in value):
        raise AssertionError('strict bounded literal rows required')
    return tuple(map(tuple, value))


def accepts(rows, values):
    return all(any(values[abs(lit)-1] == (lit > 0) for lit in row) for row in rows)


def check_records(records):
    catalogue = [r for r in records if r['kind'] in ('catalogue', 'alias')]
    relation = tuple(((u & 1)+((u >> 1) & 1)) == (((u >> 2) & 1)+2*((u >> 3) & 1)) for u in range(16))
    stats = check_catalogues(catalogue, {n: CNFSpec(4, n-4, 3, relation) for n in (4, 5)})
    descriptions = programs()
    expected = {(name, mode, case, division) for name, (n, ops) in descriptions.items()
                for mode in ('frame', 'assert')
                for case in constraints(n if mode == 'frame' else cost(n, ops)[0])
                for division in (False, True)}
    cases = [r for r in records if r['kind'] == 'program']
    if len(catalogue)+len(cases) != len(records):
        raise AssertionError('unknown fixture kind')
    keys = [(r['id'], r['mode'], r['case'], r['division']) for r in cases]
    if len(keys) != len(set(keys)) or set(keys) != expected:
        raise AssertionError('complete unique program/case/count inventory required')
    stats.update(programs=len(descriptions), profiles=0, source_valuations=0, source_tag_valuations=0,
        target_valuations=0, source_inverses=0, target_inverses=0, exact_models=0,
        division_models=0, positive_profiles=0, negative_profiles=0,
        positive_strict_pairs=0, zero_dimension_profiles=0, zero_block_profiles=0,
        constrained_profiles=0, asserted_profiles=0)
    counts = {}
    for r in cases:
        name, mode, case, division = r['id'], r['mode'], r['case'], r['division']
        n, ops = descriptions[name]
        N, M, L = cost(n, ops)
        if any(type(r[k]) is not int for k in ('n', 'target_n')) or type(division) is not bool:
            raise AssertionError('strict program dimensions/count mode required')
        if r['n'] != n or r['target_n'] != N+division:
            raise AssertionError('wrong declared program dimensions')
        if r['ops'] != [{'op': kind, 'inputs': list(literals)} for kind, literals in ops]:
            raise AssertionError('wrong typed program/wire inventory')
        for op in r['ops']:
            if any(type(v) is not int for v in op['inputs']):
                raise AssertionError('strict signed program inputs required')
        rows = literal_rows(r['constraints'], n if mode == 'frame' else N)
        if rows != constraints(n if mode == 'frame' else N)[case]:
            raise AssertionError('wrong source/final boundary case')
        c = native(n, ops, rows if mode == 'frame' else ())
        if mode == 'assert':
            for row in rows:
                c.clause(row)
        base = c.finish()
        target = CNF(N+division, base.clauses)
        if literal_rows(r['clauses'], N+division) != target.clauses:
            raise AssertionError('actual native program clauses differ from Lean')
        if (base.nvars, len(base.clauses), base.size.literals) != (N, M+len(rows), L+sum(map(len, rows))):
            raise AssertionError('program additive parameters differ')
        valid = set()
        reference = {}
        for bits in product((False, True), repeat=n):
            values = interpret(bits, ops)
            if c.evaluate(bits) != values or values[:n] != bits:
                raise AssertionError('native operational values/source coordinates differ')
            reference[bits] = values
            if accepts(rows, bits if mode == 'frame' else values):
                valid.add(bits)
        wanted_sources = {(bits, tag) for bits in valid for tag in ((False, True) if division else (None,))}
        seen_sources, images = set(), set()
        for item in r['sources']:
            bits, tag = source(item['source'], n, division)
            if (bits, tag) not in wanted_sources or (bits, tag) in seen_sources:
                raise AssertionError('complete unique valid source/tag models required')
            seen_sources.add((bits, tag))
            expected_image = reference[bits]+((tag,) if division else ())
            image = word(item['image'], N+division)
            if image != expected_image or not target.accepts(image) or source(item['source_back'], n, division) != (bits, tag):
                raise AssertionError('source image/inverse differs')
            images.add(image)
        if seen_sources != wanted_sources or len(images) != len(wanted_sources):
            raise AssertionError('missing source model/free coordinate/tag')
        if [v['u'] for v in r['targets']] != list(range(2**(N+division))):
            raise AssertionError('complete ordered target inventory required')
        models = set()
        for item in r['targets']:
            if type(item['u']) is not int or type(item['accepted']) is not bool:
                raise AssertionError('strict target valuation record required')
            w = tuple(bool(item['u'] >> i & 1) for i in range(N+division))
            good = target.accepts(w)
            if item['accepted'] != good:
                raise AssertionError('ordinary target truth differs')
            if good:
                bits, tag = source(item['decoded'], n, division)
                if (bits, tag) != (w[:n], w[-1] if division else None) or word(item['target_back'], N+division) != w:
                    raise AssertionError('target inverse/source projection differs')
                if reference[bits]+((tag,) if division else ()) != w:
                    raise AssertionError('unaccounted auxiliary model')
                models.add(w)
        if models != images or len(models) != len(valid)*(2 if division else 1):
            raise AssertionError('ordinary model count differs')
        counts[name, mode, case, division] = len(models)
        stats['profiles'] += 1
        stats['source_valuations'] += 2**n
        stats['source_tag_valuations'] += 2**n*(2 if division else 1)
        stats['target_valuations'] += 2**(N+division)
        stats['source_inverses'] += len(images)
        stats['target_inverses'] += len(models)
        stats['division_models' if division else 'exact_models'] += len(models)
        stats['positive_profiles' if models else 'negative_profiles'] += 1
        stats['zero_dimension_profiles'] += n == 0
        stats['zero_block_profiles'] += any(kind == 'empty' for kind, _ in ops)
        stats['constrained_profiles' if mode == 'frame' else 'asserted_profiles'] += 1
    for (name, mode, case, division), count in counts.items():
        if not division:
            if counts[name, mode, case, True] != 2*count:
                raise AssertionError('strict pair must double the same source count')
            stats['positive_strict_pairs'] += count > 0
    return stats


def check_fixtures(text):
    return check_records([json.loads(line) for line in text.splitlines()])


def reject_corruptions(text):
    records = [json.loads(line) for line in text.splitlines()]
    def find(**fields):
        return next(i for i, r in enumerate(records) if all(r.get(k) == v for k, v in fields.items()))
    base = find(kind='program', id='half:2:1:2', mode='frame', case='empty', division=False)
    strict = find(kind='program', id='half:2:1:2', mode='frame', case='empty', division=True)
    unused = find(kind='program', id='half:3:1:1', mode='frame', case='empty', division=False)
    mixed = find(kind='program', id='mixed', mode='frame', case='empty', division=False)
    cube = find(kind='program', id='full-half', mode='frame', case='cube8', division=False)
    catalogue = find(kind='catalogue', n=4, id=1)
    repeated = find(kind='alias', n=4, code=9)
    tautology = find(kind='alias', n=4, code=17)
    changes = [
        ('wrong-half-clause',base,lambda r:r['clauses'][0].__setitem__(0,-2)),
        ('wrong-declared-size',base,lambda r:r.__setitem__('target_n',5)),
        ('noninteger-dimension',base,lambda r:r.__setitem__('n',True)),
        ('wrong-source-image',base,lambda r:r['sources'][0]['image'].__setitem__(-1,True)),
        ('wrong-source-inverse',base,lambda r:r['sources'][0]['source_back']['bits'].__setitem__(0,True)),
        ('wrong-target-truth',base,lambda r:r['targets'][0].__setitem__('accepted',False)),
        ('wrong-target-inverse',base,lambda r:r['targets'][0]['target_back'].__setitem__(-1,True)),
        ('wrong-target-decoder',base,lambda r:r['targets'][0]['decoded']['bits'].__setitem__(0,True)),
        ('lost-free-source-bit',unused,lambda r:r['sources'][0]['source']['bits'].pop()),
        ('untyped-division-tag',strict,lambda r:r['sources'][0]['source'].__setitem__('tag',None)),
        ('missing-division-source-tag',strict,lambda r:r.__setitem__('sources',[s for s in r['sources'] if not s['source']['tag']])),
        ('missing-division-target-worlds',strict,lambda r:r.__setitem__('targets',r['targets'][:16])),
        ('wrong-compound-wiring',mixed,lambda r:r['ops'][1]['inputs'].__setitem__(0,2)),
        ('omitted-zero-block',mixed,lambda r:r['ops'].pop(0)),
        ('dropped-source-cube-clause',cube,lambda r:r['constraints'].pop()),
        ('wrong-catalogue-mask',catalogue,lambda r:r.__setitem__('mask',r['mask']^1)),
        ('wrong-catalogue-weight',catalogue,lambda r:r.__setitem__('weight',2)),
        ('wrong-repeat-alias',repeated,lambda r:r.__setitem__('representative',0)),
        ('wrong-tautology-alias',tautology,lambda r:r.__setitem__('representative',1)),
    ]
    rejected = []
    for name, index, mutate in changes:
        changed = records.copy()
        changed[index] = copy.deepcopy(records[index])
        mutate(changed[index])
        try:
            check_records(changed)
        except (AssertionError, ValueError, TypeError, KeyError):
            rejected.append(name)
        else:
            raise AssertionError('corruption accepted: '+name)
    for name, changed in (
        ('missing-program',records[:base]+records[base+1:]),
        ('duplicated-program',records+[records[base]]),
        ('omitted-zero-domain',[r for r in records if r.get('id') != 'zero0']),
        ('missing-raw-alias',records[:repeated]+records[repeated+1:])):
        try:
            check_records(changed)
        except (AssertionError, ValueError, TypeError, KeyError):
            rejected.append(name)
        else:
            raise AssertionError('corruption accepted: '+name)
    return rejected
