"""Short exact clauses for aliased ports in a signed-triple tape."""

from dataclasses import replace
from itertools import combinations

from np.families.boolean import zero_certificate
from np.model import CNF
from np.transforms.boolean import triple_to_cnf


def compact_block(triple, *, exact):
    a, b, c = triple
    for repeated, second, other in ((a, b, c), (a, c, b), (b, c, a)):
        if abs(repeated) != abs(second):
            continue
        if repeated == -second:
            return ((-other,),) if exact else ()
        if repeated == other:
            return ((),)
        if repeated == -other:
            return ((-repeated,),) if exact else ()
        if exact:
            return ((-repeated,), (other,))
        return ((repeated, other), (-repeated, -other))
    if exact:
        return (triple,) + tuple((-x, -y) for x, y in combinations(triple, 2))
    return (triple, tuple(-x for x in triple))


def compact_triple_to_cnf(source, *, width_three=False):
    """Keep the original witness codec and use the registered false branch."""
    baseline = triple_to_cnf(source, width_three=width_three)
    if zero_certificate(source):
        return baseline
    clauses = tuple(row for triple in source.clauses for row in compact_block(triple, exact=source.exact_one))
    if source.normalized and source.nvars:
        clauses += ((-1,),)
    target = CNF(source.nvars, clauses)
    return replace(baseline, id="compact_triple_to_cnf", target=target,
                   predicted_size=target.size, metadata=None)
