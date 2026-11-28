"""Independent raw-clause, complete-model and typed-fiber checks for parity proofs."""
from collections import Counter
from functools import lru_cache
import copy
import json

from np.encodings.cnf_slices import restrict_prefix
from np.formal.check_seeded_rows import strict_equal
from np.model import CNF
from np.solvers import models
from np.testing.cell_widths import bits, code
from np.testing.parity_slices import sum_cases, slice_cases, native, source_truth, sum_truth, canonical, cell_parameters

SUMS = {c['id']: c for c in sum_cases()}
SLICES = {c['id']: c for c in slice_cases()}
EVEN = (0, 3, 5, 6, 9, 10, 12, 15)


def census(mask):
    selected = [u for i, u in enumerate(EVEN) if mask >> i & 1]
    chosen = set(selected)
    closed = all(((a & b) | (a & c) | (b & c)) in chosen for a in selected for b in selected for c in selected)
    return dict(kind='census', mask=mask, chosen=selected, closed=closed, code=sum(1 << u for u in selected),
                true_counts=[sum(bool(u >> i & 1) for u in selected) for i in range(4)])


def target_metadata(kind, f, division):
    return dict(kind=kind, division=division, factor=2 if division else 1, target_n=f.nvars,
                M=f.size.clauses, L=f.size.literals, K=f.parameters['k'], clauses=[list(row) for row in f.clauses])


@lru_cache(maxsize=8)
def sum_profile(identifier, division):
    if identifier == 'canonical':
        f = canonical(division)
        n = 3
        out = None
        c = None
    else:
        case = SUMS[identifier]
        c, out = native(case)
        raw = c.finish()
        f = CNF(raw.nvars+division, raw.clauses)
        n = case['n']
        size = cell_parameters(case, division)
        if tuple(size[k] for k in ('N', 'M', 'L', 'K')) != (f.nvars, f.size.clauses, f.size.literals, f.parameters['k']):
            raise AssertionError('native sum cell differs from independent size formulas')
    row = target_metadata('canonical' if c is None else 'sum', f, division)
    if c is not None:
        row.update(case=case, out=out)
    forward = []
    sources = []
    images = set()
    tags = (False, True) if division else (None,)
    for u in range(2**n):
        source = bits(n, u)
        if c is None:
            a, b, carry = source
            parity = a != b
            image = (*source, parity != carry, parity)
            good = True
            item = dict(u=u, accepted=good, image=list(image))
        else:
            image = c.evaluate(source)
            good = source_truth(case, source)
            if image[out-1] != sum_truth(case, source) or raw.accepts(image) != good:
                raise AssertionError('actual sum or assertions disagree with original-input integer oracle')
            item = dict(u=u, accepted=good, sum=image[out-1], image=list(image))
        forward.append(item)
        if good:
            for tag in tags:
                full = image+((tag,) if division else ())
                described = dict(bits=list(source), tag=tag)
                sources.append(dict(source=described, image=list(full), source_back=described))
                images.add(full)
    complete = set(models(f))
    if complete != images:
        raise AssertionError('complete native target model set differs from source/tag images')
    targets = []
    for u in range(2**f.nvars):
        world = bits(f.nvars, u)
        good = f.accepts(world)
        if good != (world in complete):
            raise AssertionError('native model generator disagrees with independent full truth table')
        item = dict(u=u, accepted=good)
        if good:
            original = world[:n]
            tag = world[-1] if division else None
            if c is None:
                a, b, carry = original
                restored = (*original, (a != b) != carry, a != b)
            else:
                restored = c.evaluate(original)
            restored += (tag,) if division else ()
            if restored != world:
                raise AssertionError('native target inverse failed')
            item.update(decoded=dict(bits=list(original), tag=tag), target_back=list(restored))
        targets.append(item)
    row.update(forward=forward, sources=sources, targets=targets)
    return row


@lru_cache(maxsize=8)
def slice_profile(identifier):
    case = SLICES[identifier]
    n, boundary = case['n'], case['b']
    h = n-boundary
    f = CNF(n, tuple(map(tuple, case['clauses'])))
    varying = CNF(n, tuple(row for row in f.clauses if any(abs(lit) > boundary for lit in row)))
    actual_models = set(models(f))
    truth = {bits(n, u) for u in range(2**n) if f.accepts(bits(n, u))}
    if actual_models != truth:
        raise AssertionError('native full models disagree with original small truth table')
    restrictions = []
    for v in range(2**h):
        tag = bits(h, v)
        restricted = restrict_prefix(f, boundary, tag)
        pruned = restrict_prefix(varying, boundary, tag)
        expected = []
        for u in range(2**boundary):
            source = bits(boundary, u)
            if restricted.accepts(source) != f.accepts(source+tag):
                raise AssertionError('ordinary restriction changed satisfiability at a fixed assignment')
            expected.append(f.accepts(source+tag))
        restrictions.append(dict(tag=v, rows=[list(r) for r in restricted.clauses],
                                 pruned=[list(r) for r in pruned.clauses], truth=expected))
    fibers = []
    for u in range(2**boundary):
        source = bits(boundary, u)
        fs, ft = [], []
        for v in range(2**h):
            tag = bits(h, v)
            if source+tag in truth:
                fs.append(dict(helper=list(tag), image=list(source+tag), back=list(tag)))
        for v in range(2**n):
            world = bits(n, v)
            if world in truth and world[:boundary] == source:
                ft.append(dict(u=v, helper=list(world[boundary:]), back=list(world)))
        if len(fs) != len(ft):
            raise AssertionError('ordinary boundary fiber count mismatch')
        fibers.append(dict(u=u, count=len(fs), sources=fs, targets=ft))
    sources = []
    for u in range(2**boundary):
        source = bits(boundary, u)
        for v in range(2**h):
            tag = bits(h, v)
            if source+tag in truth:
                description = dict(boundary=list(source), helper=list(tag))
                sources.append(dict(source=description, image=list(source+tag), source_back=description))
    targets = []
    for u in range(2**n):
        world = bits(n, u)
        good = world in truth
        item = dict(u=u, accepted=good)
        if good:
            item.update(decoded=dict(boundary=list(world[:boundary]), helper=list(world[boundary:])), target_back=list(world))
        targets.append(item)
    return dict(kind='slice', case=case, target_n=n, clauses=[list(row) for row in f.clauses],
                restrictions=restrictions, fibers=fibers, forward=[], sources=sources, targets=targets)


def profile_key(row):
    kind = row.get('kind')
    if kind == 'census':
        if type(row.get('mask')) is not int or not 0 <= row['mask'] < 256:
            raise AssertionError('known strict integer relation mask required')
        return kind, row['mask']
    if kind == 'canonical':
        if type(row.get('division')) is not bool:
            raise AssertionError('explicit Boolean division flag required')
        return kind, row['division']
    if kind not in ('sum', 'slice') or not isinstance(row.get('case'), dict):
        raise AssertionError('known typed profile required')
    identifier = row['case'].get('id')
    if kind == 'sum':
        if identifier not in SUMS or type(row.get('division')) is not bool:
            raise AssertionError('known source case and explicit division flag required')
        return kind, identifier, row['division']
    if identifier not in SLICES:
        raise AssertionError('known restriction case required')
    return kind, identifier


def inventory_keys():
    return {('census', mask) for mask in range(256)} | {('canonical', flag) for flag in (False, True)} | \
           {('sum', key, flag) for key in SUMS for flag in (False, True)} | {('slice', key) for key in SLICES}


def check_profile(row):
    key = profile_key(row)
    if key[0] == 'census':
        expected = census(key[1])
        strict_equal(row, expected)
        if row['closed'] and len(row['chosen']) > 4:
            raise AssertionError('majority-closed parity capacity violated')
        return dict(profiles=1, closed_profiles=int(row['closed']), maximum_profiles=int(row['closed'] and len(row['chosen']) == 4))
    if key[0] in ('sum', 'canonical'):
        expected = sum_profile('canonical' if key[0] == 'canonical' else key[1], key[-1])
        strict_equal(row, expected)
        return dict(profiles=1, source_valuations=len(row['forward']), target_valuations=len(row['targets']),
                    source_inverses=len(row['sources']), target_inverses=sum(w['accepted'] for w in row['targets']),
                    native_models=len(row['sources']), constant_profiles=int(key[0] == 'sum' and row['case']['constant']),
                    zero_source_profiles=int(key[0] == 'sum' and row['case']['n'] == 0))
    expected = slice_profile(key[1])
    strict_equal(row, expected)
    return dict(profiles=1, target_valuations=len(row['targets']), restriction_profiles=len(row['restrictions']),
                restriction_worlds=sum(len(item['truth']) for item in row['restrictions']), boundary_fibers=len(row['fibers']),
                fiber_source_inverses=sum(len(item['sources']) for item in row['fibers']),
                fiber_target_inverses=sum(len(item['targets']) for item in row['fibers']),
                positive_fibers=sum(item['count'] > 0 for item in row['fibers']), zero_fibers=sum(item['count'] == 0 for item in row['fibers']),
                source_inverses=len(row['sources']), target_inverses=sum(w['accepted'] for w in row['targets']),
                zero_boundary_profiles=int(row['case']['b'] == 0), zero_helper_profiles=int(row['case']['b'] == row['case']['n']))


def check_fixtures(text):
    expected = inventory_keys()
    seen = set()
    stats = {kind: Counter() for kind in ('census', 'canonical', 'sum', 'slice')}
    counts = {}
    for line in text.splitlines():
        row = json.loads(line)
        key = profile_key(row)
        if key not in expected or key in seen:
            raise AssertionError('unique complete profile inventory required')
        stats[key[0]].update(check_profile(row))
        seen.add(key)
        if key[0] == 'sum':
            counts[key[1:]] = len(row['sources'])
    if seen != expected:
        raise AssertionError('missing source, mode, relation or restriction profile')
    positive = zero = 0
    for identifier in SUMS:
        exact, strict = counts[identifier, False], counts[identifier, True]
        if strict != 2*exact:
            raise AssertionError('strict uniform count division failed')
        positive += exact > 0
        zero += exact == 0
    if not positive or not zero:
        raise AssertionError('paired positive and zero count controls required')
    stats['sum'].update(cases=len(SUMS), positive_strict_pairs=positive, zero_strict_pairs=zero)
    return {key: dict(value) for key, value in stats.items()}


def sample_records(text):
    result, seen = [], set()
    for line in text.splitlines():
        row = json.loads(line)
        key = profile_key(row)
        if key[0] == 'census':
            wanted = key[1] in (0, 60, 255)
            group = key
        elif key[0] == 'canonical':
            wanted, group = True, key
        elif key[0] == 'sum':
            case = row['case']
            group = ('sum', case['constant'], bool(row['sources']), row['division'])
            wanted = case['n'] <= 1
        else:
            case = row['case']
            group = ('slice', case['b'] == 0, case['b'] == case['n'], bool(row['sources']))
            wanted = case['n'] <= 2
        if wanted and group not in seen:
            seen.add(group)
            result.append(row)
    return result


def reject_corruptions(examples):
    rejected = 0
    for original in examples:
        check_profile(original)
        edits = [lambda r: r.__setitem__('unexpected', True)]
        if original['kind'] == 'census':
            edits += [lambda r: r.__setitem__('closed', not r['closed']), lambda r: r.__setitem__('code', True)]
        else:
            edits += [lambda r: r.__setitem__('target_n', True), lambda r: r['clauses'].append([]), lambda r: r['targets'].pop()]
            if original['sources']:
                edits += [lambda r: r['sources'].pop(), lambda r: r['sources'][0]['image'].append(False),
                          lambda r: r['sources'][0].__setitem__('source_back', {})]
                index = next(i for i, w in enumerate(original['targets']) if w['accepted'])
                edits.append(lambda r, i=index: r['targets'][i]['target_back'].append(False))
            if original['kind'] == 'slice':
                edits += [lambda r: r['restrictions'].pop(), lambda r: r['fibers'].pop(),
                          lambda r: r['fibers'][0].__setitem__('count', True)]
            else:
                edits += [lambda r: r['forward'].pop(), lambda r: r.__setitem__('factor', 3)]
        for edit in edits:
            changed = copy.deepcopy(original)
            edit(changed)
            try:
                check_profile(changed)
            except AssertionError:
                rejected += 1
            else:
                raise AssertionError('corrupt evidence was accepted')
    return rejected
