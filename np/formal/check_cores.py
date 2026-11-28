"""Independent finite-core, retained-port and autarky boundary comparisons."""
import json
from collections import Counter
from functools import lru_cache
from itertools import combinations, product

from np.model import CNF


def _bits(u, n):
    return tuple(bool(u & (1 << i)) for i in range(n))


@lru_cache(maxsize=9)
def _library(n):
    return tuple(tuple((i+1)*(1 if code//3**i % 3 == 1 else -1)
                       for i in range(n) if code//3**i % 3) for code in range(3**n))


def _subset(rows, mask):
    return tuple(row for i, row in enumerate(rows) if mask & (1 << i))


def _shrink(rows, unsat):
    """Replay the finite algorithm; all-subset checks below are independent."""
    current = tuple(rows)
    for _ in range(len(rows)):
        for i in range(len(current)):
            smaller = current[:i]+current[i+1:]
            if unsat(smaller):
                current = smaller
                break
        else:
            return current
    return current


def _sublist(small, large):
    it = iter(large)
    return all(any(item == wanted for item in it) for wanted in small)


def _minimal(rows, unsat):
    return unsat(rows) and all(not unsat(_subset(rows, mask)) for mask in range((1 << len(rows))-1))


def _truth(n, rows):
    formula = CNF(n, tuple(rows))
    return [formula.accepts(_bits(u, n)) for u in range(2**n)]


def _fibers(n, h, rows):
    values = _truth(n+h, rows)
    return [sum(values[x+(y << n)] for y in range(2**h)) for x in range(2**n)]


def _zero_bad(n, h, rows):
    formula = CNF(n+h, tuple(rows))
    return not any(formula.accepts((False,)*n+_bits(y, h)) for y in range(2**h))


@lru_cache(maxsize=3)
def _raw_words(n):
    alphabet = tuple(v for i in range(1, n+1) for v in (i, -i))
    return tuple(word for length in range(4) for word in product(alphabet, repeat=length))


def _core_cases():
    helpers = _library(2)
    for size in (2, 3, 4):
        unsat = lambda rs: not any(_truth(2, rs))
        for core in combinations(helpers, size):
            if not _minimal(core, unsat):
                continue
            choices = [tuple(tuple(i+1 for i in range(4) if mask & (1 << i))
                             for mask in range(16) if mask.bit_count()+len(row) <= 3) for row in core]
            for boundary in product(*choices):
                if set().union(*map(set, boundary)) == {1, 2, 3, 4}:
                    yield 'core'+str(size), tuple(tuple(ports)+tuple((abs(lit)+4)*(1 if lit > 0 else -1)
                                                                  for lit in row) for ports, row in zip(boundary, core))


def check_fixtures(output):
    generic, cnfs, classified, nested = set(), set(), set(), set()
    generic_values = cnf_values = generic_bad = generic_sat = minimal_cnf = zero_hot = 0
    composite_worlds = incomplete = pure = False
    nested_values = reflected = false_inclusions = negative_required = full_extras = 0
    joint_capacity = rowwise_counter = uniform_minima = 0
    for line in output.splitlines():
        row = json.loads(line)
        kind = row['kind']
        if kind == 'nested':
            w, p, q = row['w'], row['p'], row['q']
            if (w, p, q) in nested:
                raise AssertionError('duplicate nested-fiber profile')
            nested.add((w, p, q))
            smaller = [i for i in range(w) if p & (1 << i)]
            larger = [i for i in range(w) if q & (1 << i)]
            contained, same = p & q == p, p.bit_count() == q.bit_count()
            if (row['small'], row['large'], row['contained'], row['same']) != (smaller, larger, contained, same):
                raise AssertionError('finite nested-fiber reflection mismatch')
            if contained and same:
                reflected += 1
                if smaller != larger:
                    raise AssertionError('equal-cardinality inclusion did not reflect membership')
            false_inclusions += same and not contained
            nested_values += 2*w
        elif kind == 'generic':
            w, dup, rows = row['w'], row['duplicate_worlds'], tuple(row['rows'])
            key = w, dup, rows
            if key in generic:
                raise AssertionError('duplicate generic-core profile')
            generic.add(key)
            truth = lambda rs: [all(mask & (1 << u) for mask in rs) for u in range(w)]
            bad = lambda rs: not any(truth(rs))
            core = _shrink(rows, bad)
            if (tuple(row['core']) != core or row['bad'] != bad(rows) or row['minimal'] != _minimal(core, bad) or
                    row['values'] != truth(rows) or row['core_values'] != truth(core) or not _sublist(core, rows)):
                raise AssertionError('generic minimal-core semantic mismatch')
            generic_values += 2*w
            generic_bad += bad(rows)
            generic_sat += not bad(rows)
            composite_worlds |= dup == 1
            joint = bool(w) and all(all(mask >> u & 1 == mask & 1 for mask in core) or
                                    all(mask >> u & 1 == mask >> (w-1) & 1 for mask in core) for u in range(w))
            rowwise = bool(w) and all(all((mask >> u & 1) in (mask & 1, mask >> (w-1) & 1)
                                         for mask in core) for u in range(w))
            if (row['joint_representatives'], row['rowwise_representatives']) != (joint, rowwise):
                raise AssertionError('two-world core-capacity quantifier mismatch')
            if joint and row['minimal']:
                joint_capacity += 1
                if len(core) > 2:
                    raise AssertionError('represented two-world minimal core exceeds capacity')
            if row['minimal'] and rowwise and not joint and len(core) > 2:
                rowwise_counter += 1
        elif kind == 'cnf':
            family, n, h, ident = (row[k] for k in ('family', 'n', 'h', 'id'))
            rows, core = tuple(map(tuple, row['rows'])), tuple(map(tuple, row['core']))
            key = family, n, h, ident
            if key in cnfs:
                raise AssertionError('duplicate retained-core profile')
            cnfs.add(key)
            source_fibers = _fibers(n, h, rows)
            bad = lambda rs: _zero_bad(n, h, rs)
            expected_core = _shrink(rows, bad)
            core_fibers = _fibers(n, h, core)
            zh = source_fibers[0] == 0 and all(source_fibers[1 << j] for j in range(n))
            cz = core_fibers[0] == 0 and all(core_fibers[1 << j] for j in range(n))
            helpers = {abs(lit)-n-1 for clause in core for lit in clause if abs(lit) > n}
            if (core != expected_core or row['bad'] != bad(rows) or row['minimal'] != _minimal(core, bad) or
                    row['zero_hot'] != zh or row['core_zero_hot'] != cz or row['helpers'] != len(helpers) or
                    row['values'] != _truth(n+h, rows) or row['core_values'] != _truth(n+h, core) or not _sublist(core, rows)):
                raise AssertionError('retained CNF core/count/declared-domain mismatch')
            if row['bad']:
                minimal_cnf += 1
                if not row['minimal']:
                    raise AssertionError('zero-core minimizer returned a nonminimal core')
                literals = {lit for clause in core for lit in clause}
                if any(-j in literals for j in range(1, n+1)):
                    raise AssertionError('negative boundary literal in a minimal zero-core')
                if any(not {n+i+1, -(n+i+1)} <= literals for i in helpers):
                    raise AssertionError('pure private variable in minimal zero-core')
                if len(core) >= 3 and len(helpers) < 2:
                    raise AssertionError('three-clause minimal core uses fewer than two active helpers')
            if zh:
                zero_hot += 1
                literals = {lit for clause in core for lit in clause}
                if not cz or not set(range(1, n+1)) <= literals or n+2*len(helpers) > sum(map(len, core)):
                    raise AssertionError('essential-port or signed-slot core budget failed')
                width = max(map(len, rows), default=0)
                if width < n and (h < 1 or len(rows) < 2 or sum(map(len, rows)) < n+2):
                    raise AssertionError('decision projection size lower bound failed')
                if n == 4 and max(map(len, core), default=0) <= 3 and len(core) <= 3 and len(helpers) > 2:
                    raise AssertionError('three-clause core active-helper bound failed')
            top = source_fibers[-1]
            if n == 4 and max(map(len, rows), default=0) <= 3 and source_fibers[0] == 0 and top > 0 and set(source_fibers[1:]) == {top}:
                uniform_minima += 1
                if (4+h < (6 if top > 1 else 5) or len(rows) < 4 or sum(map(len, rows)) < 10):
                    raise AssertionError('retained exact/uniform simultaneous minimum failed')
            if (source_fibers[0] == 0 and top > 0 and all(source_fibers[1 << j] == top for j in range(n))
                    and max(map(len, rows), default=0) < n):
                negative_required += 1
                if not any(-n <= lit < 0 for clause in rows for lit in clause):
                    raise AssertionError('uniform narrow interface without a negative port')
            if family == 'small':
                if rows != _subset(_library(n+h), ident):
                    raise AssertionError('small normalized inventory mismatch')
            elif family == 'raw':
                words = _raw_words(n+h)
                if rows != (words[ident],):
                    raise AssertionError('raw repeated/signed clause inventory mismatch')
            elif family in ('core2', 'core3', 'core4'):
                if (family, rows) in classified or not zh or len(set(source_fibers[1:])) <= 1:
                    raise AssertionError('minimal helper-core classification/nonuniformity mismatch')
                classified.add((family, rows))
                if family == 'core2' and any(source_fibers[15 ^ (1 << j)] != 2**h for j in range(4)):
                    raise AssertionError('two-core single-zero-port full capacity failed')
            elif family == 'pair-extra':
                library = tuple(clause for clause in _library(8) if len(clause) <= 3)
                if rows != ((1, 2, 5), (3, 4, -5), library[ident]):
                    raise AssertionError('outside-clause complete inventory changed')
                if all(source_fibers[1:]) and len(set(source_fibers[1:])) <= 1:
                    raise AssertionError('three-clause uniform OR4 counterexample')
                negative = [-(lit+1) for lit in rows[-1] if -4 <= lit < 0]
                if negative:
                    full_extras += 1
                    if any(source_fibers[15 ^ (1 << j)] != 2**h for j in negative):
                        raise AssertionError('negative outside port did not force a full-capacity fiber')
            else:
                exact = ((1, 2, -5), (-1, 5), (-2, 5), (5, 3, 4))
                named = {'decision': (exact[0], exact[3]), 'decision-free': (exact[0], exact[3]),
                         'exact': exact, 'strict': exact,
                         'width-equality': ((1, 2, 3, 4),),
                         'raw-multi': ((1, -1), (1, 1, 5), (2, 3, -5), (4, 6), (-6,))}
                if rows != named[family]:
                    raise AssertionError('named ordinary target clauses changed')
                if family in ('decision', 'decision-free', 'exact', 'strict'):
                    if source_fibers[0] or not all(source_fibers[1:]):
                        raise AssertionError('decision target does not project to OR4')
                    if family in ('decision', 'decision-free') and len(set(source_fibers[1:])) != 2:
                        raise AssertionError('decision splitter lost its nonuniform counterexample')
                    if family in ('exact', 'strict') and set(source_fibers[1:]) != {1 if family == 'exact' else 2}:
                        raise AssertionError('exact/uniform target fibers changed')
                    expected_count = {'decision': 24, 'decision-free': 192, 'exact': 15, 'strict': 30}[family]
                    if sum(source_fibers) != expected_count:
                        raise AssertionError('same-source exact/nonparsimonious strict-count comparison changed')
            cnf_values += 2*(2**(n+h))
        elif kind == 'incomplete-worlds':
            # Fin(1) has a world, while the supplied list omits it. The empty
            # formula is satisfiable. The completeness hypothesis is essential.
            if row['checked'] is not True or row['actual_sat'] is not True:
                raise AssertionError('incomplete-world counterexample lost')
            incomplete = True
        elif kind == 'pure-count':
            if ((row['source_count'], row['residual_count']) != (3, 4) or not row['updated_valid'] or
                    Counter(row['image_codes']) != Counter({1: 2, 3: 2})):
                raise AssertionError('decision-only pure autarky count-loss boundary changed')
            pure = True
        else:
            raise AssertionError('unknown core fixture kind')
    expected_generic = {(w, dup, rows) for w in range(4) for dup in (0, 1)
                        for length in range(4) for rows in product(range(2**w), repeat=length)}
    expected_generic |= {(4, dup, (10, 12, 7)) for dup in (0, 1)}
    expected_cnf = {('small', n, h, ident) for n in range(3) for h in range(3) if n+h <= 2
                    for ident in range(2**(3**(n+h)))}
    expected_cnf |= {('raw', 4, h, ident) for h in range(3)
                     for ident in range(sum((2*(4+h))**length for length in range(4)))}
    expected_cnf |= {('core3', 4, 2, i) for i in range(360)} | {('core4', 4, 2, i) for i in range(24)}
    expected_cnf |= {('core2', 4, 2, i) for i in range(12)} | {('pair-extra', 4, 4, i) for i in range(577)}
    expected_cnf |= {('decision', 4, 1, 0), ('decision-free', 4, 4, 0), ('exact', 4, 1, 0),
                     ('strict', 4, 2, 0), ('raw-multi', 4, 2, 0), ('width-equality', 4, 0, 0)}
    if (generic != expected_generic or cnfs != expected_cnf or classified != set(_core_cases()) or
            nested != {(w, p, q) for w in range(6) for p in range(2**w) for q in range(2**w)} or
            not (composite_worlds and incomplete and pure and generic_bad and generic_sat and zero_hot and
                 reflected and false_inclusions and negative_required and full_extras and joint_capacity and rowwise_counter and uniform_minima)):
        raise AssertionError('incomplete generic/retained/core-classification/autarky coverage')
    return dict(generic_profiles=len(generic),generic_valuations=generic_values,generic_unsat_profiles=generic_bad,
                generic_sat_profiles=generic_sat,cnf_profiles=len(cnfs),cnf_valuations=cnf_values,
                minimal_zero_core_profiles=minimal_cnf,zero_hot_profiles=zero_hot,two_core_profiles=12,three_core_profiles=360,
                four_core_profiles=24,nested_profiles=len(nested),nested_valuations=nested_values,
                reflected_profiles=reflected,equal_count_without_inclusion_profiles=false_inclusions,
                negative_port_required_profiles=negative_required,full_capacity_extra_profiles=full_extras,
                joint_capacity_profiles=joint_capacity,rowwise_counterexample_profiles=rowwise_counter,
                simultaneous_uniform_minimum_profiles=uniform_minima,
                incomplete_worlds_counterexample=incomplete,pure_count_counterexample=pure)
