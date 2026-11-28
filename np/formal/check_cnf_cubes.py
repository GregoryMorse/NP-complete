"""Independent exhaustive comparison of the CNF-cube and unit proof frontend.

Only the emitted signed clauses and explicit witness maps are consumed. Counts
are recomputed in the original and destination domains, including every free bit.
"""
import json
from collections import Counter
from itertools import product

from np.model import CNF


def _bits(code, n):
    return tuple(bool(code & (1 << i)) for i in range(n))


def _rows(n):
    return [tuple((i + 1) * (1 if code // 3**i % 3 == 1 else -1)
                  for i in range(n) if code // 3**i % 3)
            for code in range(3**n)]


def _base(n, mask):
    return tuple(row for i, row in enumerate(_rows(n)) if mask & (1 << i))


def _boundary():
    return [(), ((1,), (-1,)),
            tuple(tuple((i + 1) * (1 if code & (1 << i) else -1) for i in range(3))
                  for code in range(8)),
            ((1, -1), (1, 1), (2, -2), (3, -3))]


def check_fixtures(output):
    clauses = set()
    pairs = set()
    units = set()
    optima = set()
    clause_values = unit_values = optimum_values = positive_units = zero_units = 0
    for line in output.splitlines():
        row = json.loads(line)
        n = row['n']
        kind = row['kind']
        if kind == 'clause':
            literals = tuple(row['row'])
            key = n, literals
            if key in clauses:
                raise AssertionError('duplicate raw clause fixture')
            clauses.add(key)
            formula = CNF(n, (literals,))
            truth = [formula.accepts(_bits(code, n)) for code in range(2**n)]
            support = len({abs(lit) for lit in literals})
            rejected = truth.count(False)
            if (row['truth'] != truth or row['support'] != support or row['rejected'] != rejected or
                    (rejected and rejected != 2**(n-support))):
                raise AssertionError('clause-to-cube semantic mismatch')
            clause_values += len(truth)
        elif kind == 'pair':
            literals = tuple(map(tuple, row['rows']))
            key = n, literals
            if key in pairs:
                raise AssertionError('duplicate clause pair')
            pairs.add(key)
            formula = CNF(n, literals)
            count = sum(formula.accepts(_bits(code, n)) for code in range(2**n))
            support = len({abs(lit) for clause in literals for lit in clause})
            if row['support'] != support or row['models'] != count or (count and count % 15 == 0):
                raise AssertionError('two-clause spectrum mismatch')
        elif kind == 'unit':
            family, index, variable, positive = (row[k] for k in ('family', 'index', 'var', 'positive'))
            key = family, n, index, variable, positive
            if key in units:
                raise AssertionError('duplicate unit profile')
            units.add(key)
            base = _base(n, index) if family == 'normalized' else _boundary()[index]
            source = CNF(n, tuple(map(tuple, row['source'])))
            target = CNF(n, tuple(map(tuple, row['target'])))
            expected_source = ((variable+1 if positive else -variable-1,),) + base
            if source.clauses != expected_source:
                raise AssertionError('missing or changed source unit')
            if (sum(map(len, target.clauses)) >= sum(map(len, source.clauses)) or
                    max(map(len, target.clauses), default=0) > max(map(len, source.clauses), default=0)):
                raise AssertionError('unit elimination size mismatch')
            source_codes = {u for u in range(2**n) if source.accepts(_bits(u, n))}
            target_codes = {u for u in range(2**n) if target.accepts(_bits(u, n))}
            if (row['source_count'] != len(source_codes) or row['target_count'] != len(target_codes) or
                    len(target_codes) != 2*len(source_codes)):
                raise AssertionError('unit count factor mismatch')
            positive_units += bool(source_codes)
            zero_units += not source_codes
            fibers = Counter()
            if [result['code'] for result in row['results']] != list(range(2**n)):
                raise AssertionError('incomplete unit assignment enumeration')
            for result in row['results']:
                code = result['code']
                image = (code | (1 << variable)) if positive else (code & ~(1 << variable))
                if result['accepted'] != (code in target_codes) or (code in target_codes) != (image in source_codes):
                    raise AssertionError('unit substitution semantic mismatch')
                if code in target_codes:
                    tag = bool(code & (1 << variable))
                    if (result['source'], result['tag'], result['back']) != (image, tag, code):
                        raise AssertionError('unit witness inverse mismatch')
                    fibers[image, tag] += 1
                unit_values += 1
            if fibers != Counter({(code, tag): 1 for code in source_codes for tag in (False, True)}):
                raise AssertionError('unit tag fibers are not bijective')
        elif kind == 'optimum':
            variant = row['variant']
            if variant in optima:
                raise AssertionError('duplicate OR4 optimum fixture')
            optima.add(variant)
            n_expected, models_expected = {'exact': (5, 15), 'strict': (6, 30)}[variant]
            formula = CNF(n, tuple(map(tuple, row['rows'])))
            truth = [formula.accepts(_bits(code, n)) for code in range(2**n)]
            if (n != n_expected or formula.clauses != ((1, 2), (2, 3), (4, 5)) or
                    row['truth'] != truth or sum(truth) != models_expected):
                raise AssertionError('matching OR4 optimum mismatch')
            optimum_values += len(truth)
        else:
            raise AssertionError('unknown CNF-cube fixture')
    expected_clauses = {(n, literals) for n in range(4) for k in range(4)
                        for literals in product(tuple(v for i in range(1, n+1) for v in (i, -i)), repeat=k)}
    expected_pairs = {(n, (left, right)) for n in range(4) for left in _rows(n) for right in _rows(n)}
    expected_units = {('normalized', n, mask, i, b) for n in range(3)
                      for mask in range(2**(3**n)) for i in range(n) for b in (False, True)}
    expected_units |= {('boundary', 3, index, i, b) for index in range(4) for i in range(3) for b in (False, True)}
    if (clauses != expected_clauses or pairs != expected_pairs or units != expected_units or
            optima != {'exact', 'strict'} or not positive_units or not zero_units):
        raise AssertionError('incomplete CNF-cube/positive/contradictory unit coverage')
    return dict(clause_profiles=len(clauses), clause_valuations=clause_values, pair_profiles=len(pairs),
                unit_profiles=len(units), unit_valuations=unit_values, positive_unit_profiles=positive_units,
                zero_unit_profiles=zero_units, optimum_valuations=optimum_values)
