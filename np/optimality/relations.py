"""Signed Boolean constraint libraries and explicit reference-bit interfaces."""
from dataclasses import dataclass
from itertools import combinations_with_replacement
from math import comb
from .spec import CNFSpec


@dataclass(frozen=True)
class BooleanSpec(CNFSpec):
    family: str = 'exact-one'
    reference_mode: str = 'none'

    def __post_init__(self):
        if self.family not in ('cnf', 'exact-one', 'nae'):
            raise ValueError('unknown constraint family')
        if self.reference_mode not in ('none', 'free', 'anchored'):
            raise ValueError('unknown reference-bit interface')
        if self.reference_mode != 'none' and self.auxiliary < 1:
            raise ValueError('reference occupies the first declared private slot')
        if self.family != 'cnf' and self.width != 3:
            raise ValueError('signed triple families have exactly three occurrences')
        super().__post_init__()

    @property
    def capacity(self):
        return 1 << (self.auxiliary - (self.reference_mode == 'anchored'))

    def resources(self):
        if self.family == 'cnf':
            result=super().resources()
            if self.reference_mode=='anchored':
                result['assignment_rows'] //= 2
            return result
        count = comb(2 * self.nvars + 2, 3)
        rows = 1 << (self.nvars - (self.reference_mode == 'anchored'))
        return dict(assignment_rows=rows, candidate_clauses=count,
                    falsification_incidences=rows * count)


def triple_universe(spec):
    """All signed multisets: repetitions and opposite literals are retained."""
    literals = tuple(sign*v for v in range(1, spec.nvars+1) for sign in (-1, 1))
    yield from combinations_with_replacement(literals, 3)


def load_spec(data):
    return BooleanSpec(**data) if 'family' in data else CNFSpec(**data)


def make_spec(name, *, family='cnf', auxiliary=0, width=3,
              contract='exact', factor=1, reference_mode='none'):
    from .spec import named_spec
    source = named_spec(name, auxiliary, width, contract, factor)
    return BooleanSpec(source.boundary, auxiliary, width, source.relation,
                       contract, factor, family, reference_mode)
