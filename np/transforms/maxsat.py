"""Direct maxsat constructions with explicit witness contracts."""

from np.classic import _reduction
from np.families.models import MaxSAT, WeightedMaxSAT


def sat_to_maxsat(p, *, source_id="sat", weighted=False):
    out = (
        WeightedMaxSAT(p, (0,) * len(p.clauses), (True,) * len(p.clauses), 0, 1, 1)
        if weighted
        else MaxSAT(p, len(p.clauses))
    )
    return _reduction(
        "sat_to_maxsat",
        p,
        out,
        source_id,
        "weighted-partial-maxsat" if weighted else "maxsat",
        tuple,
        tuple,
        source_id=source_id,
        weighted=weighted,
    )
