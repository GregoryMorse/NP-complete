"""Minimize independent disequality tables on their original color labels."""

from dataclasses import replace

from np.families.csp import FiniteCSP
from np.transforms.graph_maps import lists_to_csp


def compact_lists_to_csp(source, *, source_id="list-3-coloring"):
    """Keep only the columns needed to express each edge's disequality."""
    baseline = lists_to_csp(source, source_id=source_id)
    original = baseline.target
    tables = []
    for (a, b), rows in original.tables:
        left, right = original.domains[a], original.domains[b]
        if len(rows) == len(left) * len(right):
            continue
        if not rows:
            tables.append(((), ()))
        elif len(left) == 1:
            tables.append(((b,), tuple((y,) for _, y in rows)))
        elif len(right) == 1:
            tables.append(((a,), tuple((x,) for x, _ in rows)))
        else:
            tables.append(((a, b), rows))
    target = FiniteCSP(original.domains, tuple(tables), "binary-csp")
    return replace(baseline, id="compact_lists_to_csp", target=target,
                   predicted_size=target.size, metadata=None)
