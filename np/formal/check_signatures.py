"""Independent exhaustive oracle for actual-clause signature and tag fixtures."""
import json
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, product

from np.model import CNF
from np.research.or5_reencoding import SOURCE, TARGET, encode, decode, code


def _bits(u, n):
    return tuple(bool(u & (1 << i)) for i in range(n))


def _normal_rows(n):
    return [tuple((i+1)*(1 if k//3**i%3 == 1 else -1) for i in range(n) if k//3**i%3)
            for k in range(3**n) if sum(bool(k//3**i%3) for i in range(n)) <= 3]


def _raw_rows(n, maximum=3):
    alphabet = tuple(v for i in range(1, n+1) for v in (i, -i))
    return [row for width in range(maximum+1) for row in product(alphabet, repeat=width)]


def _seeded(seed):
    rows = []
    for offset in range(3):
        values = [seed*(17+offset*4)+j*(11+offset*2)+offset*19 for j in range(3)]
        rows.append(tuple((v%9+1)*(1 if v & (1 << (offset%3)) else -1) for v in values))
    return tuple(rows)


def check_fixtures(output):
    signatures = Counter()
    coherence = set()
    free = set()
    actual = set()
    free_values = actual_values = 0

    @lru_cache(None)
    def rejected(n, literals):
        formula = CNF(n, (literals,))
        return sum(1 << u for u in range(2**n) if not formula.accepts(_bits(u, n)))

    for line in output.splitlines():
        row = json.loads(line)
        kind = row['kind']
        if kind == 'signature':
            n, family, rows = row['n'], row['family'], tuple(map(tuple, row['rows']))
            if len(rows) != 3:
                raise AssertionError('not a three-clause signature')
            signatures[family, n, rows] += 1
            a, b, c = ({abs(lit) for lit in clause} for clause in rows)
            sizes = [len(a), len(b), len(c), len(a & b), len(a & c), len(b & c), len(a & b & c)]
            union = len(a | b | c)
            ra, rb, rc = (rejected(n, clause) for clause in rows)
            singles = list(map(bool, (ra, rb, rc)))
            pairs = list(map(bool, (ra & rb, ra & rc, rb & rc)))
            triple = bool(ra & rb & rc)
            models = ((2**(2**n)-1) & ~(ra | rb | rc)).bit_count()
            essential = tuple(clause for clause, mask in zip(rows, (ra, rb, rc)) if mask)
            if (row['sizes'] != sizes or row['union'] != union or row['singles'] != singles or
                    row['pairs'] != pairs or row['triple'] != triple or triple != all(pairs) or
                    row['models'] != models or row['essential_count'] != models or
                    tuple(map(tuple, row['essential'])) != essential or (models and models % 31 == 0)):
                raise AssertionError('actual-CNF signature/compatibility mismatch')
            if all(singles):
                divisor = 2**(n-union)
                if models % divisor or row.get('core_count') != models//divisor:
                    raise AssertionError('actual count does not match supported signature')
            elif 'core_count' in row:
                raise AssertionError('signature applied without its non-tautology premises')
        elif kind == 'coherence':
            n, literals = row['n'], tuple(row['row'])
            key = n, literals
            if key in coherence:
                raise AssertionError('duplicate coherence case')
            coherence.add(key)
            mask = rejected(n, literals)
            if (row['falsifiable'] != bool(mask) or not 0 <= row['counter'] < 2**n or
                    (mask and not (mask & (1 << row['counter'])))):
                raise AssertionError('syntactic consistency/counterassignment mismatch')
        elif kind == 'free':
            n, mask = row['n'], row['mask']
            key = n, mask
            if key in free:
                raise AssertionError('duplicate free-bit profile')
            free.add(key)
            library = _normal_rows(n)
            rows = tuple(clause for i, clause in enumerate(library) if mask & (1 << i))
            source, target = CNF(n, rows), CNF(n+1, tuple(map(tuple, row['target'])))
            if tuple(map(tuple, row['rows'])) != rows or target.clauses != rows:
                raise AssertionError('free-bit row/parameter mismatch')
            sources = {u for u in range(2**n) if source.accepts(_bits(u, n))}
            if row['source_count'] != len(sources) or row['target_count'] != 2*len(sources):
                raise AssertionError('free-bit count mismatch')
            if [v['code'] for v in row['values']] != list(range(2**(n+1))):
                raise AssertionError('incomplete free-bit assignment enumeration')
            fibers = Counter()
            for value in row['values']:
                u = value['code']
                source_code, tag = u % 2**n, bool(u & (1 << n))
                accepted = target.accepts(_bits(u, n+1))
                if value['accepted'] != accepted or accepted != (source_code in sources):
                    raise AssertionError('free-bit semantic mismatch')
                if accepted:
                    if (value['source'], value['tag'], value['back']) != (source_code, tag, u):
                        raise AssertionError('free-bit witness inverse mismatch')
                    fibers[source_code, tag] += 1
                free_values += 1
            if fibers != Counter({(u, tag): 1 for u in sources for tag in (False, True)}):
                raise AssertionError('free-bit fibers are not bijective')
        elif kind in ('actual-source', 'actual-strict'):
            u = row['code']
            key = kind, u
            if key in actual:
                raise AssertionError('duplicate ordinary OR5 witness')
            actual.add(key)
            if kind == 'actual-source':
                values = _bits(u, 5)
                accepted = SOURCE.accepts(values)
                expected = code(encode(values), 6) if accepted else None
                if row['accepted'] != accepted or accepted and (row['image'], row['back']) != (expected, u):
                    raise AssertionError('actual OR5 exact witness mismatch')
            else:
                values = _bits(u, 7)
                accepted = CNF(7, TARGET.clauses).accepts(values)
                expected = code(decode(values[:6]), 5) if accepted else None
                if row['accepted'] != accepted or accepted and (row['image'], row['tag'], row['back']) != (expected, int(values[6]), u):
                    raise AssertionError('actual OR5 strict witness/tag mismatch')
            actual_values += 1
        else:
            raise AssertionError('unknown signature fixture kind')
    expected = Counter()
    for n in range(5):
        expected.update(('normalized', n, triple) for triple in combinations_with_replacement(_normal_rows(n), 3))
        if n <= 3:
            expected.update(('diagonal', n, (row, row, row)) for row in _raw_rows(n))
    expected.update(('raw', 2, triple) for triple in product(_raw_rows(2, 2), repeat=3))
    expected.update(('seeded', 9, _seeded(seed)) for seed in range(256))
    expected['disjoint', 9, ((1, 2, 3), (-4, 5, -6), (7, -8, 9))] += 1
    if (signatures != expected or coherence != {(n, row) for n in range(4) for row in _raw_rows(n)} or
            free != {(n, mask) for n in range(3) for mask in range(2**len(_normal_rows(n)))} or
            actual != {('actual-source', u) for u in range(32)} | {('actual-strict', u) for u in range(128)}):
        raise AssertionError('incomplete signature/coherence/free-bit/OR5 coverage')
    return dict(signature_profiles=sum(signatures.values()),unique_signature_profiles=len(signatures),
                normalized_triples=sum(count for (family, _, _), count in signatures.items() if family == 'normalized'),
                raw_triples=sum(count for (family, _, _), count in signatures.items() if family == 'raw'),
                coherence_profiles=len(coherence),free_bit_profiles=len(free),free_bit_valuations=free_values,
                actual_or5_valuations=actual_values)
