"""Use guarded ranks to build the Knapsack and Subset Sum frontiers."""

from itertools import combinations

from np.classic import ExactCover, VertexSubset
from np.families.numeric import Knapsack, SubsetSum
from np.families.set_matching import SetPacking, ThreeMatching
from np.reductions import Reduction

from . import fifteen
from ..long_walks import complete_rank, ranked_fifteen


def _mask_word(mask, n):
    return tuple(bool(mask >> i & 1) for i in range(n))


def _word_mask(word):
    return sum(1 << i for i, bit in enumerate(word) if bit)


def _knapsack(b, tagged):
    n = b + 4 + tagged
    profit = (0,) * tagged + (1,) * 4 + (0,) * b
    target = Knapsack((0,) * n, profit, 0, 1, 1, 1, 1, 1)

    def encode(index, tag):
        digit, free = divmod(index, 1 << b)
        mask = (digit + 1) | (free << 4)
        if tagged:
            mask = (mask << 1) | tag
        return _mask_word(mask, n)

    def decode(word):
        mask, tag = divmod(_word_mask(word), 2 if tagged else 1)
        digit, free = (mask & 15) - 1, mask >> 4
        return (digit << b) | free, tag

    return target, encode, decode


_COMPACT_MASKS = tuple(sorted((1 << i) | (1 << j) for i, j in combinations(range(6), 2)))
_ONE_BIT_MASKS = tuple(1 << i for i in range(15))


def _subset_sum(b, tagged, one_bit):
    active, total = (15, 1) if one_bit else (6, 2)
    masks = _ONE_BIT_MASKS if one_bit else _COMPACT_MASKS
    free = b + tagged
    target = SubsetSum((1,) * active + (0,) * free, total, 1, total.bit_length())

    def encode(index, tag):
        digit, rest = divmod(index, 1 << b)
        rest = (rest << 1) | tag if tagged else rest
        return _mask_word(masks[digit] | (rest << active), active + free)

    def decode(word):
        rest, mask = divmod(_word_mask(word), 1 << active)
        digit = masks.index(mask)
        rest, tag = divmod(rest, 2 if tagged else 1)
        return (digit << b) | rest, tag

    return target, encode, decode


def _reduce(source, source_id, count, rank, unrank, destination, layout, contract):
    b = ranked_fifteen.exponent(count)
    if contract not in ('decision', 'exact', 'strict_division'):
        raise ValueError('unknown counting contract')
    decision = contract == 'decision'
    tagged = contract == 'strict_division'
    if decision:
        target = (Knapsack((), (), 0, 0, 1, 1, 1, 1) if destination == 'knapsack'
                  else SubsetSum((), 0, 1, 1))
    elif destination == 'knapsack':
        target, encode_rank, decode_rank = _knapsack(b, tagged)
    else:
        target, encode_rank, decode_rank = _subset_sum(b, tagged, layout == 'one_bit')

    def encode(witness, tag):
        if not source.accepts(witness):
            raise ValueError('invalid source witness')
        return () if decision else encode_rank(rank(witness), tag)

    def decode(word):
        if not target.accepts(word):
            raise ValueError('invalid numeric witness')
        index, tag = (0, 0) if decision else decode_rank(word)
        return unrank(index), tag

    counting = 'decision_only' if decision else 'constant_factor' if tagged else 'bijective'
    variant = ':one_bit' if layout == 'one_bit' and not decision else ''
    return Reduction(f'{source_id}:ranked-fifteen:{destination}{variant}:{contract}', source_id,
                     destination, source, target, counting, target.size,
                     lambda w: decode(w)[0], lambda w: encode(w, 0),
                     {'count_factor': 2} if tagged else None,
                     encode if tagged else None, decode if tagged else None)


def build(source, *, destination='knapsack', layout='compact', contract='exact'):
    """Reduce a certified choice case or complete count-60 walk or tour."""
    if destination not in ('knapsack', 'subset-sum'):
        raise ValueError('unknown ranked numeric target')
    if layout != 'compact' and (layout != 'one_bit' or destination != 'subset-sum'):
        raise ValueError('unknown ranked numeric layout')
    if isinstance(source, (ExactCover, VertexSubset, SetPacking, ThreeMatching)):
        source_id, plan, negate = fifteen.analyze(source)

        def convert(mask):
            return tuple(not bit for bit in mask) if negate else mask

        return _reduce(source, source_id, plan.count, lambda w: plan.rank(convert(w)),
                       lambda i: convert(plan.unrank(i)), destination, layout, contract)
    source_id, walk = ranked_fifteen._walk_view(source)
    return _reduce(source, source_id, complete_rank.count(walk),
                   lambda w: complete_rank._rank(walk, w),
                   lambda i: complete_rank._unrank(walk, i), destination, layout, contract)
