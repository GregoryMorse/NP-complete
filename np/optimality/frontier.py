"""Complete epsilon-constraint Pareto search inside a stated finite box."""
import time
from .exact import search


def frontier(spec, max_clauses, *, max_nodes=2_000_000, seconds=30.0):
    """Nondominated (clauses,literals), with fixed slots, width and contract.

    Examine every clause budget, minimizing literals via exact feasibility.
    This can find unsupported Pareto points that weighted sums can miss.
    An interrupted call produces explicitly partial results.
    """
    if type(max_clauses) is not int or not 0 <= max_clauses <= 64:
        raise ValueError('bounded nonnegative clause budget required')
    if type(max_nodes) is not int or max_nodes < 1 or not 0 < seconds <= 3600:
        raise ValueError('bounded positive resources required')
    started = time.monotonic()
    remaining = max_nodes
    points = {}
    audited = -1

    def query(m, literals=None):
        nonlocal remaining
        time_left = seconds - (time.monotonic() - started)
        if remaining < 1 or time_left <= 0:
            raise TimeoutError
        result = search(spec, m, max_literals=literals, max_nodes=remaining, seconds=time_left)
        remaining -= result['nodes']
        if result['status'] == 'incomplete':
            raise TimeoutError
        return result

    try:
        for m in range(max_clauses + 1):
            initial = query(m)
            if initial['status'] != 'minimum_found':
                audited = m
                continue
            clauses = initial['clauses']
            low, high = 0, sum(map(len, clauses))
            while low < high:
                middle = (low + high) // 2
                result = query(m, middle)
                if result['status'] == 'minimum_found':
                    clauses = result['clauses']
                    high = sum(map(len, clauses))
                else:
                    low = middle + 1
            if sum(map(len, clauses)) != low:
                raise AssertionError('literal feasibility search lost its witness')
            points[len(clauses), low] = clauses
            audited = m
    except TimeoutError:
        pass
    nondominated = [dict(clauses=m, literals=L, formula=clauses) for (m,L),clauses in sorted(points.items())
                    if not any(a <= m and b <= L and (a,b) != (m,L) for a,b in points)]
    return dict(specification=spec.json(), max_clauses=max_clauses,
                complete_within_bounds=audited == max_clauses,
                audited_through_clause_budget=audited, points=nondominated,
                nodes=max_nodes-remaining, elapsed_seconds=time.monotonic()-started,
                scope='All canonical CNFs with these fixed slots/width/contract and at most max_clauses clauses; no global reduction claim.')
