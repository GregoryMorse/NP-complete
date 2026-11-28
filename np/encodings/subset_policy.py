"""Allocation-free cases for the exact subset-to-ILP construction."""
from dataclasses import dataclass


@dataclass(frozen=True)
class SubsetILPPlan:
    resolution: str
    keep_cardinality: bool
    value: bool = False
    flipped_prefix: int = 0


def ilp_plan(n, q, k, cover, compact=True, encoding='payload'):
    if any(type(v) is not int for v in (n, q, k)) or n < 0 or not 0 <= q <= n*(n-1)//2:
        raise ValueError('valid order, conflict count and signed threshold required')
    if type(cover) is not bool or type(compact) is not bool:
        raise ValueError('Boolean cover and compact options required')
    if type(encoding) is not str or encoding not in ('payload', 'unit-rhs', 'identity'):
        raise ValueError('payload, unit-rhs or identity ILP encoding required')
    if not compact:
        return SubsetILPPlan('rows', True)
    if (cover and k < 0) or (not cover and k > n):
        return SubsetILPPlan('false', False)
    if (cover and k == 0) or (not cover and k == n):
        return SubsetILPPlan('false' if q else 'unique', False, not cover)
    keep = k < n if cover else k > 0
    flipped = 0
    if encoding != 'identity':
        if keep:
            # These unresolved bounds satisfy 0 < k < n. With conflicts,
            # balancing shifts the cardinal RHS to zero. Without conflicts,
            # retain both the all-negative and unit-RHS field scenarios.
            gap = n-k if cover else k
            flipped = (n if cover else 0) if not q and (encoding == 'payload' or gap == 1) else k
        elif q and not cover:
            flipped = n
    return SubsetILPPlan('rows', keep, flipped_prefix=flipped)
