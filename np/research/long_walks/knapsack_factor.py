"""Use a known divisor to trade Knapsack item count for narrower integers."""

from np.reductions import Reduction

from .complete_rank import _rank, _unrank, count
from .rank_knapsack import interval


def build(source, factor):
    """Encode the pair (canonical source rank, tag) into a single cutoff."""
    if type(factor) is not int or factor < 2:
        raise ValueError('strict count recovery requires an integer factor greater than one')
    target = interval(count(source) * factor)

    def encode(witness, tag):
        if not source.accepts(witness):
            raise ValueError('invalid complete-graph walk witness')
        rank = _rank(source, witness) * factor + tag
        return tuple(bool((rank >> i) & 1) for i in range(len(target.weights)))

    def decode(word):
        if not target.accepts(word):
            raise ValueError('invalid Knapsack witness')
        value = sum(1 << i for i, bit in enumerate(word) if bit)
        rank, tag = divmod(value, factor)
        return _unrank(source, rank), tag

    return Reduction(f'complete-spanning:{source.kind}:knapsack:factor-{factor}',
                     source.kind, 'knapsack', source, target, 'constant_factor', target.parameters,
                     lambda w: decode(w)[0], lambda w: encode(w, 0), {'count_factor': factor},
                     encode, decode)
