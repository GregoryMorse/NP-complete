"""Direct functional exactly-one columns, shared by exact cover and X3C."""

from np.circuits import CircuitCNF
from .cover_incidence import indexed_columns
from .exact_one import emit


def plan(p, *, width_three=False, encoding="auto"):
    if encoding not in ("auto", "direct", "counter"):
        raise ValueError("unknown exactly-one encoding")
    columns = indexed_columns(p.sets)
    if len(columns) != p.universe:
        c = CircuitCNF(0, constant=False, width_three=width_three)
        c.clause(())
        return c
    c = CircuitCNF(len(p.sets), constant=False, width_three=width_three)
    for i in range(p.universe):
        literals = tuple(j + 1 for j in columns[i])
        compact = encoding == "counter" or encoding == "auto" and len(literals) >= 7
        emit(c, literals, compact=compact)
    return c
