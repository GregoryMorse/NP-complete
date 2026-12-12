"""Optimal CNF tapes for witness counts 15 times a power of two."""

from dataclasses import replace
from itertools import combinations

from np.families.walks import LongestWalk
from np.graphs import Graph
from np.model import CNF
from np.reductions import Reduction
from np.rubin import HamiltonianPath
from np.tsp import TSP

from . import complete_rank


def exponent(count):
    free, remainder = divmod(count, 15)
    if remainder or free <= 0 or free & (free - 1):
        raise ValueError('the witness count must be 15 times a power of two')
    return free.bit_length() - 1


def radices(free_bits):
    if free_bits < 0:
        raise ValueError('the free width must be nonnegative')
    if free_bits >= 2:
        return 6, 10, 1 << (free_bits - 2)
    return 3, 5, 1 << free_bits


def tape(free_bits, *, tagged=False):
    left, right, tail = radices(free_bits)
    a = complete_rank.interval(left)
    b = complete_rank.interval(right)
    shifted = tuple(tuple((abs(literal) + a.nvars) * (1 if literal > 0 else -1)
                          for literal in row) for row in b.clauses)
    return CNF(a.nvars + b.nvars + (tail - 1).bit_length() + tagged, a.clauses + shifted)


def codec(free_bits, *, tagged=False):
    """Return a tape and inverse maps between its models and (rank, tag)."""
    left, right, _ = radices(free_bits)
    left_bits = (left - 1).bit_length()
    right_bits = (right - 1).bit_length()
    digit_bits = left_bits + right_bits
    target = tape(free_bits, tagged=tagged)
    rank_width = target.nvars - tagged

    def encode(rank, tag=0):
        if not 0 <= rank < 15 << free_bits or not 0 <= tag <= tagged:
            raise ValueError('rank or tag is out of range')
        rest, first = divmod(rank, left)
        tail, second = divmod(rest, right)
        word = first | (second << left_bits) | (tail << digit_bits) | (tag << rank_width)
        return tuple(bool(word & (1 << i)) for i in range(target.nvars))

    def decode(witness):
        if not target.accepts(witness):
            raise ValueError('invalid 3SAT witness')
        word = sum(1 << i for i, bit in enumerate(witness) if bit)
        tag, word = divmod(word, 1 << rank_width)
        first = word & ((1 << left_bits) - 1)
        second = (word >> left_bits) & ((1 << right_bits) - 1)
        rank = ((word >> digit_bits) * right + second) * left + first
        return rank, tag

    return target, encode, decode


def _walk_view(source):
    """Reuse the canonical tuple on each guarded graph and tour relation."""
    if isinstance(source, LongestWalk):
        return source.kind, source
    if isinstance(source, HamiltonianPath):
        graph = source.graph
        return 'undirected-hamiltonian-path', LongestWalk(graph, graph.nvertices)
    if isinstance(source, Graph):
        return 'undirected-hamiltonian-cycle', LongestWalk(source, source.nvertices, 'longest-cycle')
    if isinstance(source, TSP):
        n = source.nvertices
        if n != 6 or source.budget < n * max(max(row) for row in source.weights):
            raise ValueError('TSP requires six vertices and budget at least six times the largest edge cost')
        complete = Graph(n, tuple(combinations(range(n), 2)), False)
        return 'tsp', LongestWalk(complete, n, 'longest-cycle')
    raise ValueError('expected a complete spanning walk, Hamiltonian graph, or loose six-vertex TSP')


def build(source, *, contract='exact', width_three=True):
    """Choose one of the attained frontier vectors for the guarded source."""
    source_id, walk = _walk_view(source)
    free_bits = exponent(complete_rank.count(walk))
    if contract == 'decision' or not width_three:
        reduction = complete_rank.build(walk, width_three=width_three, contract=contract)
        identifier = f'{source_id}:ranked-fifteen:{reduction.target_id}:{contract}'
        return replace(reduction, id=identifier, source_id=source_id, source=source)
    if contract not in ('exact', 'strict_division'):
        raise ValueError('unknown counting contract')
    tagged = contract == 'strict_division'
    target, encode_index, decode_index = codec(free_bits, tagged=tagged)

    def encode(witness, tag):
        if not source.accepts(witness):
            raise ValueError('invalid walk witness')
        return encode_index(complete_rank._rank(walk, witness), tag)

    def decode(witness):
        rank, tag = decode_index(witness)
        return complete_rank._unrank(walk, rank), tag

    counting = 'constant_factor' if tagged else 'bijective'
    return Reduction(f'{source_id}:ranked-fifteen:3sat:{contract}',
                     source_id, '3sat', source, target, counting, target.size,
                     lambda w: decode(w)[0], lambda w: encode(w, 0), {'count_factor': 2} if tagged else None,
                     encode if tagged else None, decode if tagged else None)
