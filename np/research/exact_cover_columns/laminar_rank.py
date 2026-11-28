"""Polynomial ordinals for Exact Cover with laminar incidence supports."""

from dataclasses import dataclass
from itertools import combinations
from math import prod

from np.classic import BinaryILP, ilp_models
from np.encodings.cover_incidence import indexed_columns
from np.encodings.rank_encodings import RankEncoding, one_constraint_multiple, ranked_cnf, ranked_ilp
from np.model import CNF


@dataclass(frozen=True)
class LaminarCover:
    rows: int
    blocks: tuple[tuple[int, ...], ...]
    free: tuple[int, ...]
    fixed_zero: tuple[int, ...]
    feasible: bool

    @property
    def radices(self):
        return tuple(map(len, self.blocks)) + (1 << len(self.free),)

    @property
    def count(self):
        return prod(self.radices) if self.feasible else 0

    def rank(self, word):
        if (not self.feasible or len(word) != self.rows or any(type(bit) is not bool for bit in word)
                or any(word[i] for i in self.fixed_zero)):
            raise ValueError('invalid indexed cover witness')
        ordinal, place = 0, 1
        for block in self.blocks:
            selected = [position for position, row in enumerate(block) if word[row]]
            if len(selected) != 1:
                raise ValueError('expected exactly one selected row in a minimal support')
            ordinal += selected[0] * place
            place *= len(block)
        free_bits = sum(1 << bit for bit, row in enumerate(self.free) if word[row])
        return ordinal + place * free_bits

    def unrank(self, index):
        if type(index) is not int or not 0 <= index < self.count:
            raise ValueError('witness rank outside indexed cover range')
        word = [False] * self.rows
        for block in self.blocks:
            index, selected = divmod(index, len(block))
            word[block[selected]] = True
        for bit, row in enumerate(self.free):
            word[row] = bool(index & (1 << bit))
        return tuple(word)


def analyze(cover):
    """Return a complete cover codec or None if the live supports cross."""
    columns = indexed_columns(cover.sets)
    rows = len(cover.sets)
    if len(columns) != cover.universe:
        return LaminarCover(rows, (), (), (), False)

    supports = sorted({tuple(column) for column in columns.values()}, key=lambda block: (len(block), block))
    support_sets = [frozenset(block) for block in supports]
    if any(a & b and not a <= b and not b <= a for a, b in combinations(support_sets, 2)):
        return None
    minimal = []
    for support in support_sets:
        inside = sum(block <= support for block in minimal)
        if inside > 1:
            return LaminarCover(rows, (), (), (), False)
        if inside == 0:
            minimal.append(support)
    used = frozenset().union(*support_sets)
    chosen = frozenset().union(*minimal)
    return LaminarCover(rows, tuple(tuple(sorted(block)) for block in minimal),
                        tuple(i for i in range(rows) if i not in used), tuple(sorted(used - chosen)), True)


def decision_target(plan, *, ilp=False):
    build = ranked_ilp if ilp else ranked_cnf
    return build(int(plan.feasible)).target


def _cost(target, ilp):
    p = target.parameters
    keys = ('n', 'm', 'nnz', 'b_A', 'b_rhs', 'integer_payload_bits') if ilp else ('n', 'm', 'L', 'k')
    return tuple(p[key] for key in keys)


def _twenty_one(target):
    if isinstance(target, BinaryILP):
        accepted = tuple(sorted(sum(1 << i for i, bit in enumerate(word) if bit) for word in ilp_models(target)))
    else:
        n = target.nvars
        accepted = tuple(value for value in range(1 << n)
                         if target.accepts(tuple(bool(value & (1 << i)) for i in range(n))))
    assert len(accepted) == 21
    return RankEncoding(21, 1, target, (), words=accepted)


def encodings(plan, *, max_active_width, ilp=False):
    """Keep nondominated exact and tagged targets among the available rank layouts."""
    build = ranked_ilp if ilp else ranked_cnf
    whole = build(plan.count)
    if plan.count == 0:
        return (whole,)
    separate = build(plan.count, radices=plan.radices)
    exact = [whole, separate] if whole.target != separate.target else [whole]
    if plan.count == 21:
        product = build(21, radices=(3, 7))
        if all(product.target != other.target for other in exact):
            exact.append(product)
        if ilp:
            exact.extend(_twenty_one(target) for target in (
                BinaryILP(5, ((-4, -4, 1, 2, 3),), (0,), 3, 1),
                BinaryILP(10, ((-2,) * 5 + (1,) * 5,), (-8,), 2, 4),
                BinaryILP(20, ((-1,) + (1,) * 19,), (0,), 2, 1),
                BinaryILP(20, ((-1,) * 20,), (-19,), 1, 6),
            ))
        else:
            exact.append(_twenty_one(CNF(6, ((1, 2), (1, 3), (-2, 4), (5, 6)))))
    sizes = tuple(_cost(choice.target, ilp) for choice in exact)
    kept = tuple(choice for choice, cost in zip(exact, sizes)
                 if not any(s != cost and all(a <= b for a, b in zip(s, cost)) for s in sizes))
    tagged = one_constraint_multiple(plan.count, max_active_width, ilp=ilp)
    if tagged is None:
        return kept
    cost = _cost(tagged.target, ilp)
    return kept if any(all(a <= b for a, b in zip(s, cost)) for s in sizes) else (*kept, tagged)
