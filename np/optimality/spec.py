"""Projection gadgets with decision, unique or uniform-count fibers."""
from dataclasses import asdict, dataclass
from itertools import combinations, product
from math import comb


@dataclass(frozen=True)
class CNFSpec:
    boundary: int
    auxiliary: int
    width: int
    relation: tuple
    contract: str = 'exact'
    factor: int = 1

    def __post_init__(self):
        for value in (self.boundary, self.auxiliary, self.width):
            if type(value) is not int or value < 0:
                raise ValueError('nonnegative integer dimensions required')
        # Guard before any exponential allocation.
        if self.boundary + self.auxiliary > 12:
            raise ValueError('at most twelve Boolean slots in this backend')
        object.__setattr__(self, 'relation', tuple(self.relation))
        if len(self.relation) != 1 << self.boundary or any(type(v) is not bool for v in self.relation):
            raise ValueError('full Boolean boundary truth table required')
        if self.contract not in ('decision', 'exact', 'uniform'):
            raise ValueError('unknown fiber contract')
        if type(self.factor) is not int or self.factor < 1:
            raise ValueError('positive integer factor required')
        if self.contract != 'uniform' and self.factor != 1:
            raise ValueError('division requires the uniform contract')
        if self.factor > self.capacity:
            raise ValueError('factor exceeds available auxiliary assignments')
        if self.resources()['falsification_incidences'] > 2_000_000:
            raise ValueError('candidate incidence budget exceeded')

    @property
    def nvars(self):
        return self.boundary + self.auxiliary

    @property
    def capacity(self):
        return 1 << self.auxiliary

    def resources(self):
        n, w = self.nvars, min(self.width, self.nvars)
        return dict(assignment_rows=1 << n,
                    candidate_clauses=sum(comb(n, j) * (1 << j) for j in range(w + 1)),
                    falsification_incidences=(1 << n) * sum(comb(n, j) for j in range(w + 1)))

    def json(self):
        return asdict(self)


def named_spec(name, auxiliary=0, width=3, contract='exact', factor=1):
    if name.startswith('or') and name[2:].isdigit():
        n = int(name[2:])
        if not 0 <= n <= 12:
            raise ValueError('bounded OR arity required')
        truth = tuple(bool(x) for x in range(1 << n))
    elif name in ('and-gate', 'or-gate', 'xor-gate'):
        n, truth = 3, []
        for x in range(8):
            a, b, z = (bool(x & (1 << i)) for i in range(3))
            value = {'and-gate': a and b, 'or-gate': a or b, 'xor-gate': a != b}[name]
            truth.append(z == value)
    elif name in ('exact-one3', 'nae3'):
        n = 3
        truth = tuple((x.bit_count() == 1 if name == 'exact-one3' else x.bit_count() in (1,2))
                      for x in range(8))
    elif name in ('true', 'false'):
        n, truth = 0, (name == 'true',)
    else:
        raise ValueError('unknown built-in boundary relation')
    return CNFSpec(n, auxiliary, width, tuple(truth), contract, factor)


def clause_universe(spec):
    """Full repeat-free, tautology-free library, including the empty clause.

    Repetitions and tautologies cannot improve clause count. Declared unused
    auxiliary slots are retained because they affect counting.
    """
    if getattr(spec, 'family', 'cnf') != 'cnf':
        from .relations import triple_universe
        yield from triple_universe(spec)
        return
    for size in range(min(spec.width, spec.nvars) + 1):
        for variables in combinations(range(1, spec.nvars + 1), size):
            for signs in product((-1, 1), repeat=size):
                yield tuple(v * s for v, s in zip(variables, signs))


def falsified(clause, assignment):
    return not any(bool(assignment & (1 << (abs(lit) - 1))) == (lit > 0) for lit in clause)


def clause_mask(spec, clause):
    return sum(1 << row for row in assignments(spec) if violated(spec, clause, row))


def assignments(spec):
    for row in range(1 << spec.nvars):
        if (getattr(spec, 'reference_mode', 'none') != 'anchored'
            or not row & (1 << spec.boundary)):
            yield row


def decoded_boundary(spec, row):
    mask = (1 << spec.boundary) - 1
    value = row & mask
    if getattr(spec, 'reference_mode', 'none') != 'none' and row & (1 << spec.boundary):
        value ^= mask
    return value


def full_mask(spec):
    return sum(1 << row for row in assignments(spec))


def violated(spec, clause, row):
    family = getattr(spec, 'family', 'cnf')
    if family == 'cnf':
        return falsified(clause, row)
    total = sum(bool(row & (1 << (abs(lit)-1))) == (lit > 0) for lit in clause)
    return total != 1 if family == 'exact-one' else total not in (1,2)


def semantic_catalog(spec):
    """One cheapest representative per predicate; omit tautologies.

    Replacement preserves all witnesses at the declared slots and never
    increases either constraint count or occurrences. This is complete for
    the two cost objectives, including repeated-literal triple constraints.
    """
    by_mask = {}
    for row in clause_universe(spec):
        mask = clause_mask(spec, row)
        if mask and (mask not in by_mask or len(row) < len(by_mask[mask])):
            by_mask[mask] = row
    return tuple((row, mask) for mask, row in by_mask.items())


def boundary_masks(spec):
    if getattr(spec, 'reference_mode', 'none') != 'none':
        masks = [0] * (1 << spec.boundary)
        for row in assignments(spec):
            masks[decoded_boundary(spec,row)] |= 1 << row
        return tuple(masks)
    return tuple(sum(1 << (x | (y << spec.boundary)) for y in range(1 << spec.auxiliary))
                 for x in range(1 << spec.boundary))


def fibers(spec, clauses):
    """Direct truth-table evaluator, independent of the optimizer model."""
    rows = [0] * (1 << spec.boundary)
    for clause in clauses:
        family = getattr(spec, 'family', 'cnf')
        if (len(clause) > spec.width
            or any(type(lit) is not int or not 1 <= abs(lit) <= spec.nvars for lit in clause)
            or (family == 'cnf' and len(set(map(abs, clause))) != len(clause))
            or (family != 'cnf' and len(clause) != 3)):
            raise ValueError('clause outside the frozen universe')
    for assignment in assignments(spec):
        if all(not violated(spec, clause, assignment) for clause in clauses):
            rows[decoded_boundary(spec, assignment)] += 1
    return tuple(rows)


def valid(spec, counts):
    if len(counts) != len(spec.relation):
        return False
    for wanted, count in zip(spec.relation, counts):
        if type(count) is not int or count < 0 or (not wanted and count):
            return False
        if wanted and (count < 1 if spec.contract == 'decision' else count != spec.factor):
            return False
    return True
