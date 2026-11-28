"""Independent raw-clause, complete-model and typed-inverse check for seeded rows."""
from collections import Counter
from functools import lru_cache
import copy
import json

from np.model import CNF
from np.solvers import models
from np.testing.seeded_rows import cases, native, value, parameters

INVENTORY = {case['id']: case for case in cases()}


def strict_equal(actual, expected):
    if type(actual) is not type(expected):
        raise AssertionError('JSON type mismatch, including Boolean versus integer')
    if isinstance(expected, dict):
        if set(actual) != set(expected):
            raise AssertionError('missing or unexpected record fields')
        for key in expected:
            strict_equal(actual[key], expected[key])
    elif isinstance(expected, list):
        if len(actual) != len(expected):
            raise AssertionError('missing, duplicated or reordered vector entries')
        for left, right in zip(actual, expected):
            strict_equal(left, right)
    elif actual != expected:
        raise AssertionError('cross-language value disagreement')


def bits(code, n):
    return tuple(bool(code >> i & 1) for i in range(n))


def code(word):
    return sum(int(flag) << i for i, flag in enumerate(word))


def target_codes(n, images):
    if n <= 9:
        return list(range(2**n))
    positions = set(range(min(n, 4))) | {n-1, n-2} | {i*n//4 for i in range(4)}
    return sorted({0, 2**n-1, *images} | {u ^ (1 << i) for u in images for i in positions})


@lru_cache(maxsize=8)
def expected_profile(identifier, division):
    case = INVENTORY[identifier]
    c, _ = native(case)
    f = c.finish()
    target = CNF(f.nvars+division, f.clauses)
    size = parameters(case, division)
    if (target.nvars, target.size.clauses, target.size.literals, target.parameters['k']) != \
            tuple(size[key] for key in ('N', 'M', 'L', 'K')):
        raise AssertionError('native layout disagrees with independent closed forms')
    forward = []
    sources = []
    images = set()
    all_images = []
    tags = (False, True) if division else (None,)
    accepted_sources = set()
    for u in range(2**case['n']):
        original = bits(u, case['n'])
        total = value(case, original)
        modular = total % 2**case['width']
        good = modular <= case['bound']
        image = c.evaluate(original)
        if f.accepts(image) != good or image[:case['n']] != original:
            raise AssertionError('native encoder disagrees with integer modular semantics')
        forward.append(dict(u=u, accepted=good, total=total, modular=modular, image=list(image)))
        for tag in tags:
            full = image+((tag,) if division else ())
            all_images.append(code(full))
            if good:
                source = dict(bits=list(original), tag=tag)
                sources.append(dict(source=source, image=list(full), source_back=source))
                images.add(full)
                accepted_sources.add(original)
    actual_models = set(models(target))
    if actual_models != images:
        raise AssertionError('complete native model set differs from accepted source/tag images')
    fibers = Counter(w[:case['n']] for w in actual_models)
    for u in range(2**case['n']):
        original = bits(u, case['n'])
        if fibers[original] != size['factor']*int(original in accepted_sources):
            raise AssertionError('boundary fiber, including a zero fiber, has wrong multiplicity')
    targets = []
    covered_models = set()
    for u in target_codes(target.nvars, all_images):
        world = bits(u, target.nvars)
        good = target.accepts(world)
        entry = dict(u=u, accepted=good)
        if good:
            original = world[:case['n']]
            tag = world[-1] if division else None
            inverse = c.evaluate(original)+((tag,) if division else ())
            if inverse != world:
                raise AssertionError('native target inverse failed')
            entry.update(decoded=dict(bits=list(original), tag=tag), target_back=list(inverse))
            covered_models.add(world)
        targets.append(entry)
    if covered_models != actual_models:
        raise AssertionError('typed inverse comparison must include every native model')
    return dict(case=case, division=division, factor=size['factor'],
                target_mode='complete' if target.nvars <= 9 else 'models', target_n=target.nvars,
                M=target.size.clauses, L=target.size.literals, K=target.parameters['k'],
                clauses=[list(row) for row in target.clauses], forward=forward, sources=sources, targets=targets)


def check_profile(row):
    if not isinstance(row, dict) or not isinstance(row.get('case'), dict):
        raise AssertionError('typed profile required')
    identifier = row['case'].get('id')
    division = row.get('division')
    if identifier not in INVENTORY or type(division) is not bool:
        raise AssertionError('known case and explicit Boolean division mode required')
    expected = expected_profile(identifier, division)
    strict_equal(row, expected)
    case = INVENTORY[identifier]
    return dict(profiles=1, source_valuations=len(row['forward']), target_valuations=len(row['targets']),
                source_inverses=len(row['sources']), target_inverses=sum(w['accepted'] for w in row['targets']),
                native_models=len(row['sources']), zero_width_profiles=int(case['width'] == 0),
                empty_term_profiles=int(not case['terms']),
                overflowing_source_worlds=sum(w['total'] >= 2**case['width'] for w in row['forward']),
                complete_target_profiles=int(row['target_mode'] == 'complete'),
                model_set_profiles=int(row['target_mode'] == 'models'))


def check_fixtures(text):
    wanted = {(identifier, division) for identifier in INVENTORY for division in (False, True)}
    seen = set()
    totals = Counter()
    counts = {}
    for line in text.splitlines():
        row = json.loads(line)
        stats = check_profile(row)
        key = row['case']['id'], row['division']
        if key not in wanted or key in seen:
            raise AssertionError('unique full construction inventory required')
        seen.add(key)
        counts[key] = len(row['sources'])
        totals.update(stats)
    if seen != wanted:
        raise AssertionError('missing construction or boundary case')
    positive = zero = 0
    for identifier in INVENTORY:
        exact, strict = counts[identifier, False], counts[identifier, True]
        if strict != 2*exact:
            raise AssertionError('factor-two division did not recover original count')
        positive += exact > 0
        zero += exact == 0
    if not positive or not zero or not totals['overflowing_source_worlds']:
        raise AssertionError('positive, zero-fiber and overflow controls required')
    return dict(totals, cases=len(INVENTORY), positive_strict_pairs=positive, zero_strict_pairs=zero)


def sample_records(text):
    result = []
    kinds = set()
    for line in text.splitlines():
        row = json.loads(line)
        if row['case']['width'] > 2:
            continue
        kind = ('empty' if not row['case']['terms'] else 'zero' if not row['sources'] else 'positive', row['division'])
        if kind not in kinds:
            kinds.add(kind)
            result.append(row)
    if len(result) != 6:
        raise AssertionError('six deterministic example classes required')
    return result


def reject_corruptions(examples):
    rejected = 0
    for original in examples:
        check_profile(original)
        edits = [lambda r: r.__setitem__('target_n', True),
                 lambda r: r.__setitem__('factor', 3),
                 lambda r: r['clauses'].append([]),
                 lambda r: r['forward'][0].__setitem__('total', -1),
                 lambda r: r['forward'][0].__setitem__('modular', True),
                 lambda r: r['forward'].pop(),
                 lambda r: r['targets'].pop()]
        if original['sources']:
            edits += [lambda r: r['sources'][0].__setitem__('image', []),
                      lambda r: r['sources'][0]['source_back'].__setitem__('tag', 'wrong'),
                      lambda r: r['sources'].pop()]
            index = next(i for i, row in enumerate(original['targets']) if row['accepted'])
            edits.append(lambda r, i=index: r['targets'][i].__setitem__('target_back', []))
        for edit in edits:
            changed = copy.deepcopy(original)
            edit(changed)
            try:
                check_profile(changed)
            except AssertionError:
                rejected += 1
            else:
                raise AssertionError('corruption was not rejected')
    return rejected
