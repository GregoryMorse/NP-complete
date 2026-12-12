"""Minimum capacity-only Knapsack weights for a fixed little-endian rank."""

from np.families.numeric import Knapsack
from np.reductions import Reduction

from .complete_rank import _rank, _unrank, count


def threshold_weights(width, cutoff):
    """Encode the predicate x <= cutoff with componentwise minimum weights."""
    if width < 0 or not 0 <= cutoff < 1 << width:
        raise ValueError('cutoff must fit the declared binary word')
    weights = []
    capacity = total = 0
    for i in range(width):
        if (cutoff >> i) & 1:
            weight = total - capacity
            capacity = total
        else:
            weight = capacity + 1
        weights.append(weight)
        total += weight
    return tuple(weights), capacity


def interval(capacity, *, tagged=False):
    width = (capacity - 1).bit_length()
    weights, cap = threshold_weights(width, capacity - 1)
    if tagged:
        weights = (0, *weights)
    return Knapsack(weights, (0,) * len(weights), cap, 0,
                    max(1, max(weights, default=0).bit_length()), 1, max(1, cap.bit_length()), 1)


def build(source, *, contract='exact'):
    capacity = count(source)
    counts = {'decision': 'decision_only', 'exact': 'bijective', 'strict_division': 'constant_factor'}
    if contract not in counts:
        raise ValueError('unknown counting contract')
    tagged = contract == 'strict_division'
    divisor = 2 if tagged else 1
    target = interval(1 if contract == 'decision' else capacity, tagged=tagged)

    def forward(witness, tag):
        if not source.accepts(witness):
            raise ValueError('invalid complete-graph walk witness')
        value = 0 if contract == 'decision' else divisor * _rank(source, witness) + tag
        return tuple(bool((value >> i) & 1) for i in range(len(target.weights)))

    def inverse(word):
        if not target.accepts(word):
            raise ValueError('invalid Knapsack witness')
        value, tag = divmod(sum(1 << i for i, bit in enumerate(word) if bit), divisor)
        return _unrank(source, value), tag

    return Reduction(f'complete-spanning:{source.kind}:knapsack:{contract}',
                     source.kind, 'knapsack', source, target, counts[contract], target.parameters,
                     lambda w: inverse(w)[0], lambda w: forward(w, 0), {'count_factor': 2} if tagged else None,
                     forward if tagged else None, inverse if tagged else None)
