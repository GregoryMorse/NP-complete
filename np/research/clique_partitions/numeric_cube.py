"""Sharp numeric references for complete graphs with two allowed blocks."""

from np.families.numeric import Knapsack, SubsetSum
from np.families.partitions import CliquePartition
from np.reductions import Reduction


def cube_reduction(source, destination, policy='exact'):
    """Build the decision, exact, or factor-two reference in its proved class."""
    if not isinstance(source, CliquePartition):
        raise TypeError('requires a clique partition instance')
    n = source.graph.nvertices
    if min(n, source.threshold) != 2 or 2 * len(source.graph.edges) != n * (n - 1):
        raise ValueError('requires a complete graph with effective block bound two')
    width = {'decision': 0, 'exact': n - 1, 'division': n}[policy]
    zeros = (0,) * width
    if destination == 'subset-sum':
        out = SubsetSum(zeros, 0, 1, 1)
    elif destination == 'knapsack':
        out = Knapsack(zeros, zeros, 0, 0, 1, 1, 1, 1)
    else:
        raise ValueError('unknown cube destination')

    def encode(word):
        if not source.accepts(word):
            raise ValueError('invalid original witness')
        return tuple(bool(label) for label in word[1:])

    def decode(bits):
        if not out.accepts(bits):
            raise ValueError('invalid target witness')
        if policy == 'decision':
            return (0,) * n
        suffix = bits[1:] if policy == 'division' else bits
        return (0, *map(int, suffix))

    def tagged(word, tag):
        return (bool(tag), *encode(word))

    def untagged(bits):
        return decode(bits), int(bits[0])

    name = f'clique-cube:{policy}:{destination}'
    if policy == 'decision':
        return Reduction(name, source.kind, destination, source, out, 'decision_only',
                         out.size, decode, None)
    if policy == 'exact':
        return Reduction(name, source.kind, destination, source, out, 'bijective',
                         out.size, decode, encode)
    return Reduction(name, source.kind, destination, source, out, 'constant_factor',
                     out.size, decode, lambda word: tagged(word, 0), {'count_factor': 2},
                     tagged, untagged)
