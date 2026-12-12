"""Use raw clause multiplicities to lower the MaxSAT cutoff safely."""

from collections import Counter

from np.families.maxsat import MaxSAT
from np.model import CNF


def multiplicity_threshold(source: CNF) -> MaxSAT:
    """Keep the original tape and reduce only the signed threshold.

    An assignment that falsifies a row falsifies all copies of that row.
    """
    rows = source.clauses
    minimum = min(Counter(rows).values(), default=0)
    return MaxSAT(source, len(rows) - minimum + 1 if rows else 0)
