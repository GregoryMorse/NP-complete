"""Sharp Knapsack tapes for complete spanning walks with 2,520 witnesses."""

from np.families.numeric import Knapsack
from np.reductions import Reduction

from . import complete_rank, rank_knapsack


# Weight-only items, profit-only items, free items, capacity.
LAYOUTS = {'payload': (6, 4, 2, 3), 'one_bit': (4, 6, 3, 1)}


def build(source, *, layout='payload', contract='exact'):
    if complete_rank.count(source) != 2520:
        raise ValueError('this codec requires 2,520 complete spanning walks')
    if layout not in LAYOUTS:
        raise ValueError('unknown Knapsack layout')
    if contract == 'decision':
        return rank_knapsack.build(source, contract=contract)
    if contract not in ('exact', 'strict_division'):
        raise ValueError('unknown counting contract')

    a, b, free, capacity = LAYOUTS[layout]
    low = tuple(mask for mask in range(1 << a) if mask.bit_count() <= capacity)
    low_index = {mask: index for index, mask in enumerate(low)}
    positive = (1 << b) - 1
    tagged = contract == 'strict_division'
    weights = (0,) * tagged + (1,) * a + (0,) * (b + free)
    profits = (0,) * (a + tagged) + (1,) * b + (0,) * free
    target = Knapsack(weights, profits, capacity, 1, 1, 1, capacity.bit_length(), 1)

    def encode(witness, tag):
        if not source.accepts(witness):
            raise ValueError('invalid walk witness')
        rank = complete_rank._rank(source, witness)
        digits, free_bits = divmod(rank, 1 << free)
        i, j = divmod(digits, positive)
        mask = low[i] | ((j + 1) << a) | (free_bits << (a + b))
        value = (mask << 1) | tag if tagged else mask
        return tuple(bool(value & (1 << i)) for i in range(len(target.weights)))

    def decode(word):
        if not target.accepts(word):
            raise ValueError('invalid Knapsack witness')
        mask = sum(1 << i for i, bit in enumerate(word) if bit)
        mask, tag = divmod(mask, 2 if tagged else 1)
        i = low_index[mask & ((1 << a) - 1)]
        j = ((mask >> a) & positive) - 1
        rank = ((i * positive + j) << free) | (mask >> (a + b))
        return complete_rank._unrank(source, rank), tag

    counting = 'constant_factor' if tagged else 'bijective'
    return Reduction(f'complete-spanning:{source.kind}:knapsack:{layout}:{contract}',
                     source.kind, 'knapsack', source, target, counting, target.parameters,
                     lambda w: decode(w)[0], lambda w: encode(w, 0), {'count_factor': 2} if tagged else None,
                     encode if tagged else None, decode if tagged else None)
