"""Completed numeric route selection for the registered CP04 layouts."""

from np.routing import build_path


SOURCE = 'vertex-clique-partition'
PREFIXES = {
    'direct': ('CP04-sat-direct', 'K25-sum-sat'),
    'compact': ('CP04-sat-compact', 'K25-sum-sat'),
    'binary': ('CP04-sat-binary', 'K25-sum-sat'),
    'compactThree': ('CP04-3sat-compact', 'K25-sum-3sat'),
    'binaryThree': ('CP04-3sat-binary', 'K25-sum-3sat'),
    'directChain': ('CP04-sat-direct', 'R02P', 'K25-sum-3sat'),
    'compactChain': ('CP04-sat-compact', 'R02P', 'K25-sum-3sat'),
    'binaryChain': ('CP04-sat-binary', 'R02P', 'K25-sum-3sat'),
}
TAILS = {
    'subset-sum': (),
    'knapsack': ('K25-sum-knapsack',),
    'partition': ('K25-sum-partition',),
}
OBJECTIVES = {
    'subset-sum': ('n', 'b_a', 'b_T', 'integer_payload_bits'),
    'knapsack': ('n', 'b_w', 'b_p', 'b_W', 'b_P', 'integer_payload_bits'),
    'partition': ('n', 'b_a', 'integer_payload_bits'),
}


def paths(destination):
    """Keep recipe names stable even when two recipes emit the same tape."""
    tail = TAILS[destination]
    return {name: steps + tail for name, steps in PREFIXES.items()}


def size_vector(destination, target):
    parameters = target.parameters
    return tuple(parameters[key] for key in OBJECTIVES[destination])


def nondominated(vectors):
    """Return all nondominated keys, retaining ties and input order."""
    return tuple(name for name, vector in vectors.items() if not any(
        other != vector and all(a <= b for a, b in zip(other, vector, strict=True))
        for other in vectors.values()
    ))


def route_frontier(instance, destination):
    """Compare final tapes using the exact ledger for each explicit route."""
    routes = {name: build_path(SOURCE, steps, instance)
              for name, steps in paths(destination).items()}
    vectors = {name: size_vector(destination, route.target) for name, route in routes.items()}
    return {name: routes[name] for name in nondominated(vectors)}
