"""Exact degree-two path elimination for unweighted MaxCut.

A path with fixed endpoints contributes length or length-1 to its optimum.
The latter case has several completions: expansion retains every one. This
native boundary relation is useful for tracing signed-wire gadgets too.
"""


def path_modules(graph):
    adj = graph.adjacency
    n = graph.nvertices
    junctions = {v for v in range(n) if len(adj[v]) != 2} | ({0} if n else set())
    reached = set()
    for start in range(n):
        if start in reached:
            continue
        component = {start}
        stack = [start]
        reached.add(start)
        while stack:
            for v in adj[stack.pop()]:
                if v not in reached:
                    reached.add(v)
                    component.add(v)
                    stack.append(v)
        if not component & junctions:
            junctions.add(min(component))
    used = set()
    modules = []
    for a in sorted(junctions):
        for b in adj[a]:
            edge = tuple(sorted((a, b)))
            if edge in used:
                continue
            used.add(edge)
            path = [a, b]
            previous, current = a, b
            while current not in junctions:
                nxt = next(v for v in adj[current] if v != previous)
                used.add(tuple(sorted((current, nxt))))
                path.append(nxt)
                previous, current = current, nxt
            modules.append(tuple(path))
    if len(used) != len(graph.edges):
        raise AssertionError("path modules must partition edges")
    return tuple(sorted(junctions)), tuple(modules)


def path_maximum(path, values):
    a, b = values[path[0]], values[path[-1]]
    length = len(path) - 1
    return (
        length
        if a is None or b is None
        else length - int((a != b) != (length % 2 == 1))
    )


def path_options(path, values, minimum):
    """All interior vectors reaching a bound, using an explicit stack."""
    length = len(path) - 1
    end = values[path[-1]]
    stack = [(0, values[path[0]], 0, ())]
    while stack:
        i, last, score, bits = stack.pop()
        remaining = length - i
        maximum = remaining - int((last != end) != (remaining % 2 == 1))
        if score + maximum < minimum:
            continue
        if remaining == 1:
            total = score + int(last != end)
            if total >= minimum:
                yield bits, total
        else:
            for bit in (True, False):
                stack.append((i + 1, bit, score + int(last != bit), bits + (bit,)))


def models(problem):
    graph = problem.graph
    n = graph.nvertices
    values = [None] * n
    junctions, modules = path_modules(graph)
    if n:
        values[0] = False
    incidence = {
        v: sum(path[0] == v or path[-1] == v for path in modules) for v in junctions
    }
    order = sorted((v for v in junctions if v != 0), key=lambda v: (-incidence[v], v))

    def expand():
        suffix = [0] * (len(modules) + 1)
        for j in reversed(range(len(modules))):
            suffix[j] = suffix[j + 1] + path_maximum(modules[j], values)
        if not modules:
            if problem.threshold <= 0:
                yield tuple(values)
            return
        depth = 0
        scores = [0] * (len(modules) + 1)
        iterators = [
            iter(path_options(modules[0], values, problem.threshold - suffix[1]))
        ]
        while depth >= 0:
            try:
                bits, score = next(iterators[depth])
            except StopIteration:
                iterators.pop()
                depth -= 1
                continue
            for v, b in zip(modules[depth][1:-1], bits):
                values[v] = b
            scores[depth + 1] = scores[depth] + score
            if depth + 1 == len(modules):
                yield tuple(values)
            else:
                depth += 1
                iterators.append(
                    iter(
                        path_options(
                            modules[depth],
                            values,
                            problem.threshold - scores[depth] - suffix[depth + 1],
                        )
                    )
                )

    def visit(i):
        if sum(path_maximum(path, values) for path in modules) < problem.threshold:
            return
        if i == len(order):
            yield from expand()
            return
        v = order[i]
        for bit in (False, True):
            values[v] = bit
            yield from visit(i + 1)
        values[v] = None

    if n:
        from .cut_elimination import boundary_maximum

        maximum = boundary_maximum(problem, junctions, modules)
        if maximum is not None:
            if maximum.maximum is None or maximum.maximum.score < problem.threshold:
                return
            if maximum.maximum.score == problem.threshold:
                for assignment in maximum.junction_assignments():
                    for v, bit in assignment.items():
                        values[v] = bit
                    yield from expand()
                return
    yield from visit(0)
