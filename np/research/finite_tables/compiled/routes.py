"""Compile signed clauses directly to normalized positive tables."""

from itertools import product
from math import comb

from np.encodings.normalization import normalized_clauses
from np.families.csp import FiniteCSP
from np.model import CNF
from np.reductions import Reduction
from np.research import bijective_context
from np.research.finite_tables.star_tables import row_tables
from np.routing import build_path

CAP = {'binary-csp': 2, 'finite-csp': 3}
CONTRACTS = ('decision', 'exact', 'strict_division')


def consumers(data, catalogue):
    entry = {f'C06-{s}': (s, 'finite-csp', 'sat_to_csp', dict(source_id=s)) for s in ('sat', '3sat')}
    return bijective_context.consumers(data, catalogue, entry,
                                       {'C07': ('finite-csp', 'binary-csp', 'csp_to_binary', {})})


def split(p, target_id):
    if target_id not in CAP:
        raise ValueError('expected a finite or binary table target')
    cap = CAP[target_id]
    rows = sorted(tuple(sorted(r, key=abs)) for r in normalized_clauses(p))
    return tuple(r for r in rows if len(r) <= cap), tuple(r for r in rows if len(r) > cap)


def shortest(wide):
    return min(range(len(wide)), key=lambda i: len(wide[i]), default=None)


def _plan(p, target_id, contract, save_variable):
    if contract not in CONTRACTS or type(save_variable) is not bool:
        raise ValueError('invalid contract or preference')
    strict = contract == 'strict_division'
    if save_variable and not strict:
        raise ValueError('only strict division needs a tag')
    small, wide = split(p, target_id)
    clone = shortest(wide) if save_variable else None
    return small, wide, int(strict and clone is None), clone


def _dimensions(n, small, wide, free, clone):
    d = tuple(map(len, wide))
    t = sum((x*x+comb(x, 2))*(1+(i == clone)) for i, x in enumerate(d))
    return (n+free+len(d), 2*(n+free)+sum(d)+(0 if clone is None else d[clone]),
            len(small)+sum(d), sum(map(len, small))+2*sum(d),
            sum(2**len(r)-1 for r in small)+t, sum(len(r)*(2**len(r)-1) for r in small)+2*t)


def dimensions(p, target_id, contract='exact', *, save_variable=False):
    """Variables, domain values, tables, scope incidences, tuples, tuple entries."""
    return _dimensions(p.nvars, *_plan(p, target_id, contract, save_variable))


def vector(q):
    v = q.parameters
    return tuple(v[k] for k in ('n', 'D', 'c', 'I', 'T', 'table_entries'))


def _direct(row):
    miss = tuple(int(lit < 0) for lit in row)
    return (tuple(abs(lit)-1 for lit in row),
            tuple(bits for bits in product((0, 1), repeat=len(row)) if bits != miss))


def through_prefix(prefix, target_id, *, contract='exact', save_variable=False):
    p = prefix.target
    if not isinstance(p, CNF) or prefix.target_id not in ('3sat', 'sat'):
        raise ValueError('expected a SAT or 3SAT prefix')
    small, wide, free, clone = _plan(p, target_id, contract, save_variable)
    strict = contract == 'strict_division'
    domains = [(0, 1)] * (p.nvars+free)
    tables = list(map(_direct, small))
    for i, r in enumerate(wide):
        copies = 1+int(i == clone)
        tables.extend(row_tables(r, len(domains), copies))
        domains.append(tuple(range(len(r)*copies)))
    q = FiniteCSP(tuple(domains), tuple(tables), target_id)
    if vector(q) != _dimensions(p.nvars, small, wide, free, clone):
        raise AssertionError('table size mismatch')

    def encode(w, tag):
        if not p.accepts(w) or type(tag) is not int or not 0 <= tag <= int(strict):
            raise ValueError('invalid SAT witness or tag')
        y = list(map(int, w))
        if free:
            y.append(tag)
        for i, r in enumerate(wide):
            first = next(j for j, a in enumerate(r) if w[abs(a)-1] == (a > 0))
            y.append(2*first+tag if i == clone else first)
        return tuple(y)

    def decode(y):
        if not q.accepts(y):
            raise ValueError('invalid table assignment')
        tag = y[p.nvars] if free else (0 if clone is None else y[p.nvars+clone] % 2)
        return tuple(map(bool, y[:p.nvars])), tag

    step = Reduction('clause-tables', prefix.target_id, target_id, p, q,
                     'constant_factor' if strict else 'bijective', q.size,
                     lambda y: decode(y)[0], lambda w: encode(w, 0),
                     dict(count_factor=2, clone=clone) if strict else None,
                     encode if strict else None, decode if strict else None)
    return bijective_context.surround(prefix, step, build_path(target_id, (), q))


def build(p, target_id='binary-csp', *, contract='exact', save_variable=False, source_id='sat'):
    return through_prefix(build_path(source_id, (), p), target_id, contract=contract,
                          save_variable=save_variable)
