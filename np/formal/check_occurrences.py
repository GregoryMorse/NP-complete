"""Independent per-boundary private-unit tags and retained OR4 witness maps."""
import json
from collections import Counter

from np.model import CNF


def _bits(u, n):
    return tuple(bool(u & (1 << i)) for i in range(n))


def _library(n):
    return tuple(tuple((i+1)*(1 if code//3**i % 3 == 1 else -1)
                       for i in range(n) if code//3**i % 3) for code in range(3**n))


def _subset(rows, mask):
    return tuple(row for i, row in enumerate(rows) if mask & (1 << i))


def _residual(rows, variable, value):
    satisfied = variable if value else -variable
    return tuple(tuple(lit for lit in row if abs(lit) != variable) for row in rows if satisfied not in row)


def check_fixtures(output):
    units, sources, exact, strict = set(), set(), set(), set()
    unit_values = fibers = positive = zero = products = 0
    single_port = missing_unit = zero_factor = False
    exact_rows = ((1, 2, -5), (-1, 5), (-2, 5), (5, 3, 4))
    for line in output.splitlines():
        row = json.loads(line)
        kind = row['kind']
        if kind == 'private-unit':
            family, n, h, ident, v, b = (row[k] for k in ('family', 'n', 'h', 'id', 'v', 'b'))
            key = family, n, h, ident, v, b
            if key in units or not 0 <= v < h:
                raise AssertionError('duplicate/invalid private-unit profile')
            units.add(key)
            rows, target = tuple(map(tuple, row['rows'])), tuple(map(tuple, row['target']))
            literal = (n+v+1)*(1 if b else -1)
            if family == 'small':
                base = _subset(_library(n+h), ident)
            elif family == 'uniform':
                base = exact_rows
            elif family in ('raw', 'raw-contradiction'):
                base = ((-3, 1), (2, 4, 4), (4, -4))
                if family == 'raw-contradiction':
                    base = ((-3,),)+base
            elif family == 'zero-factor':
                base = ((-5,),)
            else:
                raise AssertionError('unknown private-unit family')
            if rows != ((literal,),)+base or target != _residual(rows, n+v+1, b):
                raise AssertionError('private-unit concrete rows/variable-ID mismatch')
            removed_clauses = sum(literal in clause for clause in rows)
            removed_occurrences = sum(len(clause) if literal in clause else
                                      sum(abs(lit) == n+v+1 for lit in clause) for clause in rows)
            target_width = max((len(clause)-sum(abs(lit) == n+v+1 for lit in clause)
                                for clause in rows if literal not in clause), default=0)
            if ((row['removed_clauses'], row['removed_occurrences']) != (removed_clauses, removed_occurrences) or
                    row['target_width'] != target_width or row['predicted_width'] != target_width or
                    len(target)+removed_clauses != len(rows) or sum(map(len, target))+removed_occurrences != sum(map(len, rows))):
                raise AssertionError('exact private-unit clause/occurrence parameter partition failed')
            if sum(map(len, target)) >= sum(map(len, rows)) or max(map(len, target), default=0) > max(map(len, rows), default=0):
                raise AssertionError('unit cost/width bound failed')
            source_formula, target_formula = CNF(n+h, rows), CNF(n+h, target)
            if [fiber['x'] for fiber in row['fibers']] != list(range(2**n)):
                raise AssertionError('incomplete private-unit boundary enumeration')
            source_counts, target_counts = [], []
            for fiber in row['fibers']:
                x = fiber['x']
                boundary = _bits(x, n)
                original = {y for y in range(2**h) if source_formula.accepts(boundary+_bits(y, h))}
                residual = {y for y in range(2**h) if target_formula.accepts(boundary+_bits(y, h))}
                if (fiber['source_count'], fiber['target_count']) != (len(original), len(residual)) or len(residual) != 2*len(original):
                    raise AssertionError('private-unit per-boundary factor is not two')
                if [value['y'] for value in fiber['values']] != list(range(2**h)):
                    raise AssertionError('incomplete private helper enumeration')
                image = Counter()
                for value in fiber['values']:
                    y = value['y']
                    accepted = y in residual
                    if (value['source'], value['accepted']) != (y in original, accepted):
                        raise AssertionError('private-unit Boolean semantics mismatch')
                    if accepted:
                        original_y = y | (1 << v) if b else y & ~(1 << v)
                        tag = bool(y & (1 << v))
                        back = original_y | (1 << v) if tag else original_y & ~(1 << v)
                        if (value['image'], value['tag'], value['back']) != (original_y, tag, back) or back != y or original_y not in original:
                            raise AssertionError('private-unit witness/tag inverse mismatch')
                        image[original_y, tag] += 1
                        products += 1
                    unit_values += 2
                if image != Counter({(source, tag): 1 for source in original for tag in (False, True)}):
                    raise AssertionError('private-unit maps do not cover the complete product')
                source_counts.append(len(original));target_counts.append(len(residual))
                fibers += 1;positive += bool(original);zero += not original
            if family == 'uniform':
                factor = 2**(h-2)
                if source_counts != [0]+[factor]*15 or target_counts != [0]+[2*factor]*15:
                    raise AssertionError('uniform private-unit reconstruction changed')
            if family == 'zero-factor':
                if any(source_counts+target_counts) or sum(map(len, rows)) != 2 or sum(map(len, target)) != 0:
                    raise AssertionError('zero-factor size-bound counterexample lost')
                zero_factor = True
        elif kind == 'source':
            u = row['u']
            if u in sources or row['accepted'] != bool(u):
                raise AssertionError('source witness inventory mismatch')
            sources.add(u)
            if u:
                code = u+16*bool(u & 3)
                if (row['exact'], row['back']) != (code, u) or len(row['strict']) != 2:
                    raise AssertionError('exact source-witness map failed')
                for tag, value in zip((False, True), row['strict']):
                    if (value['tag'], value['target'], value['back_source'], value['back_tag']) != (tag, code+32*tag, u, tag):
                        raise AssertionError('strict source/tag witness inverse failed')
        elif kind in ('exact', 'strict'):
            u = row['u'];seen = exact if kind == 'exact' else strict
            if u in seen:
                raise AssertionError('duplicate ordinary target witness')
            seen.add(u)
            accepted = CNF(5 if kind == 'exact' else 6, exact_rows).accepts(_bits(u, 5 if kind == 'exact' else 6))
            if row['accepted'] != accepted:
                raise AssertionError('ordinary exact/strict target truth mismatch')
            if accepted:
                if (row['source'], row['back']) != (u % 16, u):
                    raise AssertionError('ordinary target/source witness inverse failed')
                if kind == 'strict' and row['tag'] != bool(u & 32):
                    raise AssertionError('uniform-two tag mismatch')
        elif kind == 'single-port':
            if row['values'] != [False, True]:
                raise AssertionError('one-port boundary-unit counterexample changed')
            single_port = True
        elif kind == 'missing-unit':
            if row['unit_present'] or row['source'] != [False, True, True, True] or row['target'] != [True]*4:
                raise AssertionError('missing-unit count-factor counterexample changed')
            missing_unit = True
        else:
            raise AssertionError('unknown occurrence fixture')
    expected = {('small', n, h, ident, v, b) for n in range(3) for h in range(3) if n+h <= 2
                for ident in range(2**(3**(n+h))) for v in range(h) for b in (False, True)}
    expected |= {('uniform', 4, h, 0, 1, b) for h in (2, 4) for b in (False, True)}
    expected |= {('raw', 2, 2, 0, 0, True), ('raw-contradiction', 2, 2, 0, 0, True), ('zero-factor', 4, 1, 0, 0, True)}
    if (units != expected or sources != set(range(16)) or exact != set(range(32)) or strict != set(range(64)) or
            not (single_port and missing_unit and zero_factor and positive and zero)):
        raise AssertionError('incomplete private-unit/ordinary-witness boundary coverage')
    return dict(unit_profiles=len(units),parameter_profiles=len(units),unit_valuations=unit_values,boundary_fibers=fibers,
                positive_fibers=positive,zero_fibers=zero,product_witnesses=products,witness_valuations=112,
                guard_valuations=10,single_port_counterexample=single_port,missing_unit_counterexample=missing_unit,
                zero_factor_counterexample=zero_factor)
