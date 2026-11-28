"""Direct exact ILP rows, with resolved boundaries and vacuous-row removal."""
from ..classic import _ilp, _reduction, conflict_pairs
from ..encodings.subset_policy import ilp_plan
from ..encodings.ilp_polarity import flip_prefix, flip_mask
from ..encodings.subset_masks import choose_mask


def build(p, *, compact=True, encoding='payload', mask_strategy='checked-greedy'):
    n = p.graph.nvertices
    cover = p.kind == 'vertex-cover'
    m = len(p.graph.edges)
    q = n*(n-1)//2-m if p.kind == 'clique' else m
    plan = ilp_plan(n, q, p.threshold, cover, compact, encoding)
    mask = choose_mask(p, plan, mask_strategy)
    if plan.resolution == 'false':
        target = _ilp(0, ((),), (-1,))
        encode = decode = lambda _: ()
    elif plan.resolution == 'unique':
        target = _ilp(0, (), ())
        encode = lambda _: ()
        # Reconstruct only when requested; the constructor allocates no n-bit
        # source vector for a resolved instance.
        decode = lambda _: (plan.value,)*n
    else:
        rows, rhs = [], []
        sign = -1 if cover else 1
        prefix = plan.flipped_prefix
        for a, b in conflict_pairs(p):
            row = [0]*n
            flip_a, flip_b = (a < prefix, b < prefix) if mask is None else (mask[a], mask[b])
            row[a] = -sign if flip_a else sign
            row[b] = -sign if flip_b else sign
            rows.append(row)
            rhs.append(sign*(1-int(flip_a)-int(flip_b)))
        if plan.keep_cardinality:
            cardinal_sign = 1 if cover else -1
            rows.append([-cardinal_sign if (i < prefix if mask is None else mask[i]) else cardinal_sign for i in range(n)])
            rhs.append(cardinal_sign*(p.threshold-prefix))
        target = _ilp(n, rows, rhs)
        encode = decode = (lambda word: flip_prefix(word, prefix)) if mask is None else (lambda word: flip_mask(word, mask))
    result = _reduction('subset_to_ilp', p, target, p.kind, 'binary-ilp', encode, decode,
        compact=compact, encoding=encoding, mask_strategy=mask_strategy)
    result.metadata['subset_ilp'] = dict(resolution=plan.resolution,
        keep_cardinality=plan.keep_cardinality, compact=compact, encoding=encoding,
        flipped_prefix=plan.flipped_prefix if mask is None else None,
        baseline_prefix=plan.flipped_prefix, flipped_mask=mask,
        mask_strategy=mask_strategy)
    return result
