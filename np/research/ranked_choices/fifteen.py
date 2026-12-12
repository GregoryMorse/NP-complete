"""Use the proved SAT frontier on products of independent indexed choices."""

from dataclasses import replace

from np.classic import ExactCover, VertexSubset, _conflicts
from np.encodings.rank_encodings import ranked_cnf, ranked_ilp
from np.families.set_matching import SetPacking, ThreeMatching, conflict_masks
from np.reductions import Reduction

from ..exact_cover_columns import laminar_rank
from ..long_walks import complete_rank, ranked_fifteen


def cluster_blocks(masks):
    """Partition a conflict graph into cliques and check that each is isolated."""
    remaining = (1 << len(masks)) - 1
    blocks = []
    while remaining:
        first = (remaining & -remaining).bit_length() - 1
        group = masks[first] | (1 << first)
        if group & ~remaining:
            raise ValueError('conflict components must be cliques')
        block = []
        pending = group
        while pending:
            bit = pending & -pending
            row = bit.bit_length() - 1
            if masks[row] != group ^ bit:
                raise ValueError('conflict components must be cliques')
            block.append(row)
            pending ^= bit
        blocks.append(tuple(block))
        remaining ^= group
    return tuple(blocks)


def analyze(source):
    if isinstance(source, ExactCover):
        plan = laminar_rank.analyze(source)
        if plan is None or not plan.feasible:
            raise ValueError('the cover must have satisfiable laminar supports')
        return 'exact-cover', plan, False
    if isinstance(source, VertexSubset):
        masks = _conflicts(source)
        negate = source.kind == 'vertex-cover'
        threshold = len(masks) - source.threshold if negate else source.threshold
    elif isinstance(source, (SetPacking, ThreeMatching)):
        masks = conflict_masks(source.sets)
        negate = False
        threshold = source.threshold
    else:
        raise ValueError('expected indexed exact cover, a graph subset, set packing, or threshold 3DM')
    blocks = cluster_blocks(masks)
    if threshold != len(blocks):
        raise ValueError('the threshold must select one index per conflict component')
    return source.kind, laminar_rank.LaminarCover(len(masks), blocks, (), (), True), negate


def reduce_ranked(source, source_id, count, rank, unrank, *, destination, contract):
    exponent = ranked_fifteen.exponent(count)
    if destination not in ('sat', '3sat', 'binary-ilp'):
        raise ValueError('unknown ranked target')
    if contract not in ('decision', 'exact', 'strict_division'):
        raise ValueError('unknown counting contract')
    tagged = contract == 'strict_division'
    interval = ranked_ilp if destination == 'binary-ilp' else ranked_cnf
    if contract == 'decision':
        encoding = interval(1)
        target = encoding.target
        encode_rank = lambda rank, tag: encoding.encode(0)
        decode_rank = encoding.decode
        counting = 'decision_only'
    elif destination == '3sat':
        target, encode_rank, decode_rank = ranked_fifteen.codec(exponent, tagged=tagged)
        counting = 'constant_factor' if tagged else 'bijective'
    else:
        divisor = 2 if tagged else 1
        encoding = replace(interval(count * divisor), source_count=count, divisor=divisor)
        target, encode_rank, decode_rank = encoding.target, encoding.encode, encoding.decode
        counting = 'constant_factor' if tagged else 'bijective'

    def encode(witness, tag):
        if not source.accepts(witness):
            raise ValueError('invalid source witness')
        return encode_rank(0 if contract == 'decision' else rank(witness), tag)

    def decode(witness):
        index, tag = decode_rank(witness)
        return unrank(index), tag

    return Reduction(f'{source_id}:ranked-fifteen:{destination}:{contract}',
                     source_id, destination, source, target, counting, target.size,
                     lambda w: decode(w)[0], lambda w: encode(w, 0), {'count_factor': 2} if tagged else None,
                     encode if tagged else None, decode if tagged else None)


def build(source, *, destination='3sat', contract='exact'):
    source_id, plan, negate = analyze(source)

    def convert(mask):
        return tuple(not bit for bit in mask) if negate else mask

    return reduce_ranked(source, source_id, plan.count, lambda w: plan.rank(convert(w)),
                         lambda i: convert(plan.unrank(i)), destination=destination, contract=contract)


def walk_ilp(source, *, contract='exact'):
    """Share the ILP target with the existing walk, cycle and tour ranks."""
    source_id, walk = ranked_fifteen._walk_view(source)
    return reduce_ranked(source, source_id, complete_rank.count(walk), lambda w: complete_rank._rank(walk, w),
                         lambda i: complete_rank._unrank(walk, i), destination='binary-ilp', contract=contract)
