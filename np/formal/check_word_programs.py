"""Independent native clauses, integer results, model sets and both inverse maps."""
from collections import Counter
from functools import lru_cache
import copy
import json

from np.model import CNF
from np.solvers import models
from np.testing.word_programs import cases, native, oracle, parameters, result_value
try:
    from .check_seeded_rows import bits, code, strict_equal, target_codes
except ImportError:
    from check_seeded_rows import bits, code, strict_equal, target_codes

INVENTORY = {case['id']: case for case in cases()}


@lru_cache(maxsize=8)
def expected_profile(identifier, division):
    case = INVENTORY[identifier]
    c, ports = native(case)
    base = c.finish()
    target = CNF(base.nvars+division, base.clauses)
    size = parameters(case, division)
    if (target.nvars, target.size.clauses, target.size.literals, target.parameters['k']) != tuple(size[k] for k in ('N', 'M', 'L', 'K')):
        raise AssertionError('native word layout disagrees with independent size functions')
    forward, sources, all_images, images = [], [], [], set()
    tags = (False, True) if division else (None,)
    for u in range(2**case['n']):
        original = bits(u, case['n'])
        expected = oracle(case, original)
        image = c.evaluate(original)
        actual = result_value(image, ports)
        if actual != expected['modular'] or base.accepts(image) != expected['accepted'] or image[:case['n']] != original:
            raise AssertionError('native result, original coordinates or asserted predicate is wrong')
        forward.append(dict(u=u, **expected, result=actual, image=list(image)))
        for tag in tags:
            full = image+((tag,) if division else ())
            all_images.append(code(full))
            if expected['accepted']:
                source = dict(bits=list(original), tag=tag)
                sources.append(dict(source=source, image=list(full), source_back=source))
                images.add(full)
    actual_models = set(models(target))
    if images != actual_models:
        raise AssertionError('complete native model set differs from source/tag images')
    fibers = Counter(w[:case['n']] for w in actual_models)
    for u in range(2**case['n']):
        original = bits(u, case['n'])
        if fibers[original] != size['factor']*int(oracle(case, original)['accepted']):
            raise AssertionError('wrong positive or zero boundary fiber')
    targets, covered = [], set()
    for u in target_codes(target.nvars, all_images):
        world = bits(u, target.nvars)
        good = target.accepts(world)
        entry = dict(u=u, accepted=good)
        if good:
            original, tag = world[:case['n']], world[-1] if division else None
            inverse = c.evaluate(original)+((tag,) if division else ())
            if inverse != world:
                raise AssertionError('target reconstruction is not an inverse')
            entry.update(decoded=dict(bits=list(original), tag=tag), target_back=list(inverse))
            covered.add(world)
        targets.append(entry)
    if covered != actual_models:
        raise AssertionError('every native model must be checked through the typed inverse')
    return dict(case=case, division=division, factor=size['factor'], ports=list(ports),
        target_mode='complete' if target.nvars <= 9 else 'models', target_n=target.nvars,
        M=size['M'], L=size['L'], K=size['K'], clauses=[list(row) for row in target.clauses],
        forward=forward, sources=sources, targets=targets)


def check_profile(row):
    if not isinstance(row, dict) or not isinstance(row.get('case'), dict):
        raise AssertionError('complete typed profile required')
    identifier, division = row['case'].get('id'), row.get('division')
    if identifier not in INVENTORY or type(division) is not bool:
        raise AssertionError('known case and Boolean count contract required')
    strict_equal(row, expected_profile(identifier, division))
    case = INVENTORY[identifier]
    return dict(profiles=1, source_valuations=len(row['forward']), target_valuations=len(row['targets']),
        source_inverses=len(row['sources']), target_inverses=sum(w['accepted'] for w in row['targets']),
        native_models=len(row['sources']), complete_profiles=int(row['target_mode'] == 'complete'),
        model_set_profiles=int(row['target_mode'] == 'models'), zero_width_profiles=int(case['width'] == 0),
        zero_source_profiles=int(case['n'] == 0), constant_profiles=int(case['constant']),
        overflowing_source_worlds=sum(w['total'] >= 2**case['width'] for w in row['forward']))


def check_fixtures(text):
    wanted = {(identifier, division) for identifier in INVENTORY for division in (False, True)}
    totals = {kind: Counter() for kind in ('word', 'row')}
    seen, counts = set(), {}
    for line in text.splitlines():
        row = json.loads(line)
        stats = check_profile(row)
        key = row['case']['id'], row['division']
        if key not in wanted or key in seen:
            raise AssertionError('unique complete construction inventory required')
        seen.add(key)
        counts[key] = len(row['sources'])
        totals[row['case']['kind']].update(stats)
    if seen != wanted:
        raise AssertionError('missing construction or count contract')
    for kind in totals:
        positive = zero = cases_count = 0
        for identifier, case in INVENTORY.items():
            if case['kind'] != kind:
                continue
            cases_count += 1
            exact, strict = counts[identifier, False], counts[identifier, True]
            if strict != 2*exact:
                raise AssertionError('exact division must recover the original count')
            positive += exact > 0
            zero += exact == 0
        if not positive or not zero:
            raise AssertionError('positive strict increases and zero controls required')
        totals[kind].update(cases=cases_count, positive_strict_pairs=positive, zero_strict_pairs=zero)
    return {kind: dict(stats) for kind, stats in totals.items()}


def sample_records(text):
    result, seen = [], set()
    for line in text.splitlines():
        row = json.loads(line)
        c = row['case']
        group = c['kind'], min(c['width'], 2), bool(row['sources']), row['division'], c['constant']
        if c['width'] <= 3 and group not in seen:
            seen.add(group)
            result.append(row)
    return result


def reject_corruptions(examples):
    rejected = 0
    for original in examples:
        check_profile(original)
        edits = [lambda r: r.__setitem__('unexpected', True), lambda r: r.__setitem__('target_n', True),
                 lambda r: r.__setitem__('factor', 3), lambda r: r['clauses'].append([]),
                 lambda r: r['targets'].pop(), lambda r: r['forward'][0].__setitem__('result', -1)]
        if original['ports']:
            edits.append(lambda r: r['ports'].pop())
        if original['sources']:
            edits += [lambda r: r['sources'].pop(), lambda r: r['sources'][0]['image'].append(False),
                      lambda r: r['sources'][0].__setitem__('source_back', {})]
            index = next(i for i, w in enumerate(original['targets']) if w['accepted'])
            edits.append(lambda r, i=index: r['targets'][i]['target_back'].append(False))
        for edit in edits:
            changed = copy.deepcopy(original)
            edit(changed)
            try:
                check_profile(changed)
            except AssertionError:
                rejected += 1
            else:
                raise AssertionError('corrupted word evidence was accepted')
    return rejected
