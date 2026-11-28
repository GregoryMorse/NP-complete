"""Independently check private allocations and actual forward-ID OR4 compilers."""
import json
from collections import Counter
from itertools import product

from np.model import CNF
from np.reductions import cnf_to_3cnf


def _bits(u, n):
    return tuple(bool(u & (1 << i)) for i in range(n))


def _code(bits):
    return sum(int(b) << i for i, b in enumerate(bits))


def _raw_rows(n, h, family):
    lits = tuple((i+1)*(1 if i % 2 == 0 else -1) for i in range(n+h))
    return ((), ((),), (lits, lits[::-1]), (lits+lits, tuple(-x for x in lits)))[family]


def check_fixtures(output):
    layouts, compilers = set(), set()
    layout_values = compiler_values = model_witnesses = compiler_witnesses = 0
    nonuniform = division_savings = 0
    exact_rows = ((1, 2, -5), (-1, 5), (-2, 5), (5, 3, 4))
    decision_rows = (exact_rows[0], exact_rows[-1])
    samples = {
        'empty': (0, ()), 'unused': (3, ()),
        'positive-unit': (1, ((1, 1, 1, 1),)),
        'tautology': (1, ((1, -1, 1, -1),)),
        'contradiction': (1, ((1, 1, 1, 1), (-1, -1, -1, -1))),
        'or4': (4, ((1, 2, 3, 4),)),
        'signed-pair': (4, ((1, 2, 3, 4), (-1, 2, -3, 4))),
        'all-binary-clauses': (2, ((1, 1, 2, 2), (-1, -1, 2, 2),
                                  (1, 1, -2, -2), (-1, -1, -2, -2))),
    }
    for line in output.splitlines():
        row = json.loads(line)
        if row['kind'] == 'layout':
            family, n, m, ident = (row[k] for k in ('family', 'n', 'm', 'id'))
            key = family, n, m, ident
            if key in layouts:
                raise AssertionError('duplicate private-layout profile')
            layouts.add(key)
            h = tuple(row['h'])
            if family == 'raw':
                mask, variant = divmod(ident, 4)
                if h != tuple(mask//3**i % 3 for i in range(m)):
                    raise AssertionError('incorrect private block declarations')
                rows = tuple(_raw_rows(n, hi, variant) for hi in h)
            elif family in ('or4-decision', 'or4-exact', 'or4-local-division'):
                expected_h = 2 if family == 'or4-local-division' else 1
                if n != 4 or h != (expected_h,)*m or ident != 0:
                    raise AssertionError('incorrect OR4 layout declaration')
                rows = ((decision_rows if family == 'or4-decision' else exact_rows),)*m
            else:
                raise AssertionError('unknown private-layout family')
            if tuple(tuple(map(tuple, block)) for block in row['rows']) != rows:
                raise AssertionError('incorrect raw local rows')
            total = n+sum(h)
            coords = tuple(tuple(range(n+sum(h[i+1:]), n+sum(h[i:]))) for i in range(m))
            if tuple(map(tuple, row['coordinates'])) != coords:
                raise AssertionError('private coordinate allocation mismatch')
            flat_coords = tuple(v for block in coords for v in block)
            if len(set(flat_coords)) != sum(h) or set(flat_coords) != set(range(n, total)):
                raise AssertionError('private intervals overlap or omit a declared bit')
            target_rows = tuple(tuple((1 if lit > 0 else -1)*
                                     (abs(lit) if abs(lit) <= n else coords[i][abs(lit)-n-1]+1)
                                     for lit in clause) for i, block in enumerate(rows) for clause in block)
            if tuple(map(tuple, row['target'])) != target_rows:
                raise AssertionError('flattened clause/sign mismatch')
            if (row['clauses'], row['occurrences']) != (sum(map(len, rows)), sum(len(c) for b in rows for c in b)):
                raise AssertionError('concrete additive parameter map mismatch')
            formula = CNF(total, target_rows)
            local = tuple(CNF(n+hi, block) for hi, block in zip(h, rows))
            if [v['u'] for v in row['values']] != list(range(2**total)):
                raise AssertionError('private-layout assignment inventory incomplete')
            images, fibers = set(), Counter()
            for value in row['values']:
                u = value['u']
                x = u & (2**n-1)
                helpers = tuple((u >> (n+sum(h[:i]))) & (2**hi-1) for i, hi in enumerate(h))
                image = x+sum(int(bool(helpers[i] & (1 << j))) << coord
                              for i, block in enumerate(coords) for j, coord in enumerate(block))
                decoded_helpers = tuple(sum(int(bool(u & (1 << coord))) << j
                                            for j, coord in enumerate(block)) for block in coords)
                if (value['image'], value['back_x'], tuple(value['back_helpers']), value['decoded_x'],
                        tuple(value['decoded_helpers']), value['restored']) != (image, x, helpers, x, decoded_helpers, u):
                    raise AssertionError('private allocation witness inverse mismatch')
                images.add(image)
                blocks = tuple(p.accepts(_bits(x, n)+_bits(y, hi)) for p, y, hi in zip(local, helpers, h))
                decoded_blocks = tuple(p.accepts(_bits(x, n)+_bits(y, hi))
                                       for p, y, hi in zip(local, decoded_helpers, h))
                accepted = formula.accepts(_bits(u, total))
                if (value['accepted'], value['image_accepted'], tuple(value['blocks']), tuple(value['decoded_blocks'])) != (
                        accepted, formula.accepts(_bits(image, total)), blocks, decoded_blocks):
                    raise AssertionError('flattened/local Boolean evaluation mismatch')
                if accepted != all(decoded_blocks) or formula.accepts(_bits(image, total)) != all(blocks):
                    raise AssertionError('private block conjunction does not match target')
                if accepted:
                    fibers[x] += 1
                    if (value['model_x'], tuple(value['model_helpers']), value['model_back']) != (x, decoded_helpers, u):
                        raise AssertionError('ordinary-model subtype bridge mismatch')
                    model_witnesses += 1
                layout_values += 1
            if images != set(range(2**total)):
                raise AssertionError('private allocation not onto declared target assignments')
            if family.startswith('or4-'):
                expected = {x: (1 if family == 'or4-exact' else 2**m if family == 'or4-local-division' else
                                2**m if x & 3 and x & 12 else 1) for x in range(1, 16)}
                if dict(fibers) != expected:
                    raise AssertionError('whole-formula OR4 fiber counts mismatch')
                if family == 'or4-decision':
                    if fibers[1] != 1 or fibers[5] != 2**m or sum(fibers.values()) <= 15:
                        raise AssertionError('decision-only nonparsimony witness missing')
                    nonuniform += 1
                if family == 'or4-local-division' and m > 1:
                    if total <= n+m+1:
                        raise AssertionError('shared division bit fails to save variables')
                    division_savings += 1
        elif row['kind'] == 'compiler':
            label = row['label']
            if label in compilers or label not in samples:
                raise AssertionError('duplicate/unknown concrete compiler sample')
            compilers.add(label)
            n, clauses = samples[label]
            if (row['n'], tuple(map(tuple, row['source']))) != (n, clauses):
                raise AssertionError('source compiler sample mismatch')
            source = CNF(n, clauses)
            reduction = cnf_to_3cnf(source)
            target_n, target_rows = row['target_n'], tuple(map(tuple, row['target']))
            if target_n != reduction.target.nvars or target_rows != reduction.target.clauses:
                raise AssertionError('concrete compiler disagrees with Python emitter')
            if (target_n, len(target_rows), sum(map(len, target_rows))) != (n+len(clauses), 4*len(clauses), 10*len(clauses)):
                raise AssertionError('OR4 concrete exact parameter map mismatch')
            source_models = {u for u in range(2**n) if source.accepts(_bits(u, n))}
            source_images = {}
            for field, domain_n in (('sources', n), ('exact', target_n), ('strict', target_n+1)):
                if [v['u'] for v in row[field]] != list(range(2**domain_n)):
                    raise AssertionError('concrete compiler finite domain incomplete')
                formula = source if field == 'sources' else CNF(domain_n, target_rows)
                seen, tags = Counter(), set()
                for value in row[field]:
                    u = value['u']
                    accepted = formula.accepts(_bits(u, domain_n))
                    if value['accepted'] != accepted:
                        raise AssertionError('concrete compiler Boolean semantics mismatch')
                    compiler_values += 1
                    if not accepted:
                        continue
                    compiler_witnesses += 1
                    if field == 'sources':
                        image = _code(reduction.encode(_bits(u, n)))
                        if (value['image'], value['back'], value['tagged']) != (image, u, [image, image+2**target_n]):
                            raise AssertionError('concrete source/exact/global-tag encoder mismatch')
                        source_images[u] = image
                    else:
                        original = u & (2**n-1)
                        if value['source'] != original or value['back'] != u or original not in source_models:
                            raise AssertionError('concrete exact/global-tag inverse mismatch')
                        if u % (2**target_n) != source_images[original]:
                            raise AssertionError('target completion is not the canonical helper vector')
                        if field == 'strict':
                            tag = bool(u >> target_n)
                            if value['tag'] != tag:
                                raise AssertionError('global division tag reconstructed incorrectly')
                            tags.add((original, tag))
                        seen[original] += 1
                if field != 'sources':
                    factor = 1 if field == 'exact' else 2
                    if dict(seen) != {u: factor for u in source_models}:
                        raise AssertionError('concrete exact/strict per-source multiplicity mismatch')
                    if field == 'strict' and tags != set(product(source_models, (False, True))):
                        raise AssertionError('global division product witness inventory incomplete')
        else:
            raise AssertionError('unknown layout fixture kind')
    expected_layouts = {('raw', n, m, 4*sum(hi*3**i for i, hi in enumerate(h))+f)
                        for n in range(3) for m in range(4) for h in product(range(3), repeat=m)
                        if sum(h) <= 4 for f in range(4)}
    expected_layouts |= {(name, 4, m, 0) for name in ('or4-decision', 'or4-exact', 'or4-local-division') for m in (1, 2, 3)}
    if layouts != expected_layouts or compilers != set(samples) or (nonuniform, division_savings) != (3, 2):
        raise AssertionError('layout/OR4 compiler boundary coverage incomplete')
    return dict(layout_profiles=len(layouts), layout_valuations=layout_values, model_witnesses=model_witnesses,
                compiler_profiles=len(compilers), compiler_valuations=compiler_values,
                compiler_witnesses=compiler_witnesses, nonuniform_profiles=nonuniform,
                shared_division_saving_profiles=division_savings)


def check_guard_rejections(output):
    """Coverage, coordinate and reconstruction checks must reject bad evidence."""
    lines = output.splitlines()
    rows = [json.loads(line) for line in lines]
    allocation = next(i for i, r in enumerate(rows) if r['kind'] == 'layout' and
                      r['family'] == 'raw' and r['n'] == 1 and r['h'] == [1, 1] and r['id'] % 4 == 2)
    compiler = next(i for i, r in enumerate(rows) if r['kind'] == 'compiler' and r['label'] == 'or4')
    empty = next(i for i, r in enumerate(rows) if r['kind'] == 'layout' and
                 r['family'] == 'raw' and (r['n'], r['m'], r['id']) == (0, 0, 0))

    def bad_coordinates(r):
        r['coordinates'][0][0] = r['coordinates'][1][0]

    def bad_literal(r):
        r['target'][0][0] *= -1

    def bad_assignment_inverse(r):
        r['values'][0]['image'] ^= 1

    def missing_assignment(r):
        r['values'].pop()

    def bad_cost(r):
        r['clauses'] += 1

    def bad_tag(r):
        next(v for v in r['strict'] if v['accepted'])['tag'] ^= True

    def repeated_tag_image(r):
        image = next(v for v in r['sources'] if v['accepted'])['tagged']
        image[1] = image[0]

    mutations = [(name, allocation, mutation) for name, mutation in (
        ('overlapping-private-coordinates', bad_coordinates), ('changed-emitted-sign', bad_literal),
        ('wrong-assignment-inverse', bad_assignment_inverse), ('missing-target-assignment', missing_assignment),
        ('incorrect-additive-cost', bad_cost))]
    mutations += [('wrong-global-division-tag', compiler, bad_tag),
                  ('duplicated-source-tag-image', compiler, repeated_tag_image)]
    rejected = []
    for name, index, mutate in mutations:
        changed = json.loads(lines[index])
        mutate(changed)
        corrupted = lines.copy()
        corrupted[index] = json.dumps(changed)
        try:
            check_fixtures('\n'.join(corrupted))
        except AssertionError:
            rejected.append(name)
        else:
            raise AssertionError('layout checker accepted corruption: '+name)
    try:
        check_fixtures('\n'.join(lines[:empty]+lines[empty+1:]))
    except AssertionError:
        rejected.append('omitted-empty-layout')
    else:
        raise AssertionError('layout checker accepted an omitted empty profile')
    return rejected
