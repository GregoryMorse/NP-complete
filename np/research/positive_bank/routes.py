"""Optimize polarity before the registered positive exact-one allocator."""

from dataclasses import replace

from np.families.boolean import TripleFormula
from np.reductions import Reduction
from np.research import bijective_context
from np.routing import build_path
from np.transforms.boolean import exact_one_positive

SIGNED = '1-in-3sat'
POSITIVE = 'positive-1-in-3sat'
STEP = 'B04-exact-positive'
CONTRACTS = ('decision', 'exact', 'strict_division')


def consumers(data, catalogue):
    specs = {STEP: (SIGNED, POSITIVE, 'exact_one_positive', {})}
    return bijective_context.consumers(data, catalogue, specs, {})


def through_prefix(prefix, *, contract='exact'):
    result = build(prefix.target, contract=contract)
    return bijective_context.surround(prefix, result, build_path(POSITIVE, (), result.target))


def polarities(p):
    """Return labels to flip and labels needing both signs, with one-based IDs."""
    if not isinstance(p, TripleFormula) or p.kind != SIGNED:
        raise ValueError('expected a signed exact-one formula')
    literals = {x for row in p.clauses for x in row}
    negative = {-x for x in literals if x < 0}
    return negative - literals, negative & literals


def dimensions(n, m, mixed, *, strict=False):
    """Variable, clause and occurrence counts including the empty bank."""
    variables = n + mixed + 2*int(mixed > 0) + int(strict)
    clauses = m + mixed + int(mixed > 0)
    return variables, clauses, 3*clauses


def build(p, *, contract='exact'):
    """The decision case retains the exact bijection. The strict tag is optional."""
    if contract not in CONTRACTS:
        raise ValueError('unknown counting contract')
    flips, mixed = polarities(p)
    strict = contract == 'strict_division'
    recoded = replace(p, clauses=tuple(tuple(-x if abs(x) in flips else x for x in row)
                                       for row in p.clauses))
    core = exact_one_positive(recoded)
    q = replace(core.target, nvars=core.target.nvars + int(strict))
    if (q.nvars, len(q.clauses), q.parameters['L']) != dimensions(
            p.nvars, len(p.clauses), len(mixed), strict=strict):
        raise AssertionError('positive exact-one size formula failed')

    def switch(word):
        return tuple(not bit if i in flips else bit for i, bit in enumerate(word, 1))

    def forward(w, tag):
        if not p.accepts(w) or type(tag) is not int or not 0 <= tag <= int(strict):
            raise ValueError('expected an accepted source and valid tag')
        body = core.encode(switch(w))
        return body + (bool(tag),) if strict else body

    def back(y):
        if not q.accepts(y):
            raise ValueError('invalid positive witness')
        body, tag = (y[:-1], int(y[-1])) if strict else (y, 0)
        return switch(core.decode(body)), tag

    return Reduction(f'positive-bank-{contract}', SIGNED, POSITIVE, p, q,
                     'constant_factor' if strict else 'bijective', q.size,
                     lambda y: back(y)[0], lambda w: forward(w, 0),
                     dict(count_factor=1+int(strict)),
                     forward if strict else None, back if strict else None)
