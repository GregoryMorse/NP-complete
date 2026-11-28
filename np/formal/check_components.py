"""Independent model, support-cut and prime-scope checks for component proofs."""
import json
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import gcd

from np.model import CNF


def _bits(u, n):
    return tuple(bool(u & (1 << i)) for i in range(n))


@lru_cache(None)
def _library(n, partition, selected):
    rows = [tuple((i+1)*(1 if k//3**i % 3 == 1 else -1) for i in range(n) if k//3**i % 3)
            for k in range(3**n)]
    return tuple(row for row in rows if all(bool(partition & (1 << (abs(lit)-1))) == selected for lit in row))


def _subformula(library, mask):
    return tuple(row for i, row in enumerate(library) if mask & (1 << i))


def _raw_rows(n):
    alphabet = tuple(v for i in range(1, n+1) for v in (i, -i))
    return [row for width in range(3) for row in product(alphabet, repeat=width)]


def _raw_pairs():
    return [(((1, 1), (1, -2, -2)), ((3, 3), (4, -4), (4, 4))),
            (((1, -1), (2, -2)), ((3, -3),)),
            (((1, 1), (-1, -1)), ((3, 4),)), (((),), ()), ((), ())]


def _rename(rows, variables):
    index = {v: i+1 for i, v in enumerate(variables)}
    return tuple(tuple(index[abs(lit)]*(1 if lit > 0 else -1) for lit in row) for row in rows)


def check_fixtures(output):
    splits, guards, cuts, residues = set(), set(), set(), set()
    valuations = positive = zero = rejected_guards = applicable_cuts = 0
    composite = tight = False
    for line in output.splitlines():
        row = json.loads(line)
        kind = row['kind']
        if kind == 'split':
            family, n, p, li, ri = (row[k] for k in ('family', 'n', 'partition', 'li', 'ri'))
            key = family, n, p, li, ri
            if key in splits:
                raise AssertionError('duplicate component profile')
            splits.add(key)
            lv = [i+1 for i in range(n) if p & (1 << i)]
            rv = [i+1 for i in range(n) if not p & (1 << i)]
            if family == 'exhaustive':
                left = _subformula(_library(n, p, True), li)
                right = _subformula(_library(n, p, False), ri)
            elif family == 'composite-15':
                left, right = ((1, 2), (2, 3)), ((4, 5),)
            elif family == 'raw-disjoint':
                left, right = _raw_pairs()[li]
            else:
                raise AssertionError('unknown component family')
            if (tuple(map(tuple, row['left'])) != left or tuple(map(tuple, row['right'])) != right or
                    row['ln'] != len(lv) or row['rn'] != len(rv) or not lv or not rv):
                raise AssertionError('component source/layout mismatch')
            lrows, rrows = _rename(left, lv), _rename(right, rv)
            if tuple(map(tuple, row['left_rows'])) != lrows or tuple(map(tuple, row['right_rows'])) != rrows:
                raise AssertionError('component concrete variable-ID mismatch')
            source, lformula, rformula = CNF(n, left+right), CNF(len(lv), lrows), CNF(len(rv), rrows)
            sources = {u for u in range(2**n) if source.accepts(_bits(u, n))}
            lefts = {u for u in range(2**len(lv)) if lformula.accepts(_bits(u, len(lv)))}
            rights = {u for u in range(2**len(rv)) if rformula.accepts(_bits(u, len(rv)))}
            if (row['source_count'], row['left_count'], row['right_count']) != (len(sources), len(lefts), len(rights)) or len(sources) != len(lefts)*len(rights):
                raise AssertionError('independent component count mismatch')
            positive += bool(sources)
            zero += not sources
            if [value['code'] for value in row['values']] != list(range(2**n)):
                raise AssertionError('incomplete component assignment enumeration')
            fibers = Counter()
            for value in row['values']:
                u = value['code']
                left_code = sum(int(bool(u & (1 << (v-1)))) << i for i, v in enumerate(lv))
                right_code = sum(int(bool(u & (1 << (v-1)))) << i for i, v in enumerate(rv))
                accepted = u in sources
                if value['accepted'] != accepted or accepted != (left_code in lefts and right_code in rights):
                    raise AssertionError('component model-product semantic mismatch')
                if accepted:
                    if (value['left'], value['right'], value['back']) != (left_code, right_code, u):
                        raise AssertionError('component witness inverse mismatch')
                    fibers[left_code, right_code] += 1
                valuations += 1
            if fibers != Counter({(l, r): 1 for l in lefts for r in rights}):
                raise AssertionError('component witness product is not bijective')
            if family == 'composite-15':
                if (len(sources), len(lefts), len(rights)) != (15, 5, 3) or not len(lefts) % 15 or not len(rights) % 15:
                    raise AssertionError('composite-modulus counterexample lost')
                composite = True
        elif kind == 'guard':
            n, p, rows = row['n'], row['partition'], tuple(map(tuple, row['rows']))
            key = n, p, rows
            if key in guards:
                raise AssertionError('duplicate partition-guard case')
            guards.add(key)
            a, b = rows
            expected = (0 < p < 2**n-1 and all(p & (1 << (abs(lit)-1)) for lit in a)
                        and all(not p & (1 << (abs(lit)-1)) for lit in b))
            if row['eligible'] != expected:
                raise AssertionError('unsafe or missing disjoint-partition guard')
            rejected_guards += not expected
        elif kind == 'cuts':
            n, family, masks = row['n'], row['family'], tuple(row['masks'])
            key = family, n, masks
            if key in cuts:
                raise AssertionError('duplicate four-support profile')
            cuts.add(key)
            if len(masks) != 4 or any(not 0 <= mask < 2**n for mask in masks):
                raise AssertionError('invalid support mask')
            a, b, c, d = masks
            sizes, union = [mask.bit_count() for mask in masks], (a | b | c | d).bit_count()
            overlaps = [(a & (b | c | d)).bit_count(), (b & (a | c | d)).bit_count(),
                        (c & (a | b | d)).bit_count(), (d & (a | b | c)).bit_count(),
                        ((a | b) & (c | d)).bit_count(), ((a | c) & (b | d)).bit_count(),
                        ((a | d) & (b | c)).bit_count()]
            if row['sizes'] != sizes or row['union'] != union or row['cuts'] != overlaps:
                raise AssertionError('four-support cut arithmetic mismatch')
            if max(sizes) <= 2 and union >= 6:
                applicable_cuts += 1
                if 0 not in overlaps:
                    raise AssertionError('four-binary support-cut counterexample')
            if family == 'tight':
                if union != 5 or 0 in overlaps or sum(sizes)-union != 3:
                    raise AssertionError('tight support-bound counterexample lost')
                tight = True
        elif kind == 'residue':
            value = row['value']
            if value in residues or row['gcd'] != gcd(31, value):
                raise AssertionError('prime residue certificate mismatch')
            residues.add(value)
        else:
            raise AssertionError('unknown component fixture')
    expected_splits = {('exhaustive', n, p, li, ri) for n in (2, 3) for p in range(1, 2**n-1)
                       for li in range(2**len(_library(n, p, True))) for ri in range(2**len(_library(n, p, False)))}
    expected_splits.add(('composite-15', 5, 7, 0, 0))
    expected_splits |= {('raw-disjoint', 4, 3, i, 0) for i in range(5)}
    expected_cuts = {('raw', n, masks) for n in range(4)
                     for masks in product([mask for mask in range(2**n) if mask.bit_count() <= 2], repeat=4)}
    expected_cuts |= {('pairs', n, masks) for n in range(9)
                      for masks in combinations_with_replacement([mask for mask in range(2**n) if mask.bit_count() == 2], 4)}
    expected_cuts.add(('tight', 5, (3, 6, 12, 24)))
    expected_guards = {(n, p, (a, b)) for n in range(3) for p in range(2**n) for a in _raw_rows(n) for b in _raw_rows(n)}
    if (splits != expected_splits or cuts != expected_cuts or guards != expected_guards or
            residues != set(range(96)) or not (positive and zero and composite and tight and applicable_cuts and rejected_guards)):
        raise AssertionError('incomplete component/prime-scope/cut-boundary coverage')
    return dict(split_profiles=len(splits),split_valuations=valuations,positive_split_profiles=positive,
                zero_split_profiles=zero,guard_profiles=len(guards),rejected_guard_profiles=rejected_guards,
                support_cut_profiles=len(cuts),applicable_cut_profiles=applicable_cuts,residue_profiles=len(residues),
                composite_modulus_counterexample=composite,tight_support_counterexample=tight)
