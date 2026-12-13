"""Three residual demands per ternary clause in indexed Exact Cover."""

from np.classic import CoverSize, ExactCover, normalized_clauses
from np.model import CNF
from np.reductions import Reduction
from np.research import bijective_context
from np.routing import build_path

CONTRACTS = ('decision', 'exact', 'strict_division')


def consumers(data, catalogue):
    specs = {'X01': ('3sat', 'exact-cover', 'threecnf_to_exact_cover', {})}
    yield from bijective_context.consumers(data, catalogue, specs, {})


def dimensions(n, clauses, contract):
    if contract not in CONTRACTS:
        raise ValueError('unknown counting contract')
    if () in clauses:
        return CoverSize(1, 0, 0)
    units = sum(len(c) == 1 for c in clauses)
    pairs = sum(len(c) == 2 for c in clauses)
    triples = len(clauses) - units - pairs
    width = 3 if contract == 'decision' else 4
    return CoverSize(n + units + pairs + width * triples,
                     2*n + pairs + (width+1)*triples + int(contract == 'strict_division'),
                     2*n + units + 3*pairs + 3*width*triples)


def _port(lit):
    return 2*(abs(lit)-1) + int(lit > 0)


def _matrix(n, clauses, decision, strict):
    if () in clauses:
        return ExactCover(1, ())
    rows = [[i] for i in range(n) for _ in range(2)]
    element = n

    def add(*indices):
        nonlocal element
        for i in indices:
            rows[i].append(element)
        element += 1

    for clause in clauses:
        j = len(rows)
        if len(clause) == 1:
            add(_port(clause[0]))
        elif len(clause) == 2:
            x, y = clause
            rows.append([])
            add(_port(-x), _port(-y), j)
        else:
            x, y, z = clause
            if decision:
                # The remaining demands are (not x, y, z).
                rows.extend([] for _ in range(4))
                add(_port(x), j, j+2)
                add(_port(-y), j, j+1)
                add(_port(-z), j+2, j+3)
            else:
                # (not y, not z, x), plus one element to resolve the tie.
                rows.extend([] for _ in range(5))
                add(_port(y), j, j+2)
                add(_port(z), j, j+3)
                add(_port(-x), j, j+1)
                add(_port(-z), j+2, j+4)
    if strict:
        rows.append([])
    return ExactCover(element, tuple(map(tuple, rows)))


def build(p, *, contract='exact'):
    if not isinstance(p, CNF) or not p.is_3cnf:
        raise ValueError('expected a CNF of width at most three')
    clauses = normalized_clauses(p)
    size = dimensions(p.nvars, clauses, contract)
    decision, strict = contract == 'decision', contract == 'strict_division'
    q = _matrix(p.nvars, clauses, decision, strict)
    if q.size != size:
        raise AssertionError('exact cover dimension mismatch')

    def encode(w, tag):
        if not p.accepts(w) or type(tag) is not int or not 0 <= tag <= int(strict):
            raise ValueError('invalid assignment or tag')
        selected = [v for b in w for v in (not b, b)]
        for clause in clauses:
            if len(clause) < 2:
                continue
            values = tuple(w[abs(lit)-1] == (lit > 0) for lit in clause)
            if len(values) == 2:
                selected.append(all(values))
            else:
                x, y, z = values
                if decision:
                    a, c = not x and y, not x and not y and z
                    selected.extend((a, y and not a, c, z and not c))
                else:
                    a, c = not y and not z, not y and z
                    selected.extend((a, x and not a, c, y and not z, z and not c))
        if strict:
            selected.append(bool(tag))
        return tuple(selected)

    def decode(y):
        if not q.accepts(y):
            raise ValueError('invalid cover')
        return tuple(y[1:2*p.nvars:2]), int(y[-1]) if strict else 0

    return Reduction('three-port-exact-cover', '3sat', 'exact-cover', p, q,
                     'decision_only' if decision else 'constant_factor' if strict else 'bijective',
                     size, lambda y: decode(y)[0], lambda w: encode(w, 0),
                     {} if decision else dict(count_factor=1+int(strict)),
                     encode if strict else None, decode if strict else None)


def through_prefix(prefix, *, contract='exact'):
    if prefix.target_id != '3sat':
        raise ValueError('expected a prefix ending in 3SAT')
    r = build(prefix.target, contract=contract)
    return bijective_context.surround(prefix, r, build_path(r.target_id, (), r.target))
