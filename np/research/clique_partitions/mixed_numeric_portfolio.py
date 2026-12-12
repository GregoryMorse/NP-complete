"""Compare all CP04 prefixes with either exact positional numeric suffix."""

from np.families.partitions import CliquePartition
from np.reductions import count_factor
from np.research.mixed_radix.numeric_routes import RECIPES, through_prefix, vector
from np.routing import build_path

from .numeric_cube import cube_reduction
from .numeric_frontier import PREFIXES, SOURCE, nondominated


ENDPOINTS = ('subset-sum', 'knapsack', 'partition', 'oriented-partition')


def positional_plans(source, endpoint, *, mixed_only=False, divisor=None):
    """Construct comparable routes, sharing each emitted CNF across its suffixes."""
    if endpoint not in ENDPOINTS:
        raise ValueError('unknown clique-partition numeric endpoint')
    if divisor is not None and (endpoint != 'oriented-partition' or type(divisor) is not int or divisor not in (1, 2)):
        raise ValueError('divisor must be one or two for oriented Partition')
    recipes = ('mixed',) if mixed_only else RECIPES
    plans = {}
    for label, steps in PREFIXES.items():
        prefix = build_path(SOURCE, steps[:-1], source)
        for recipe in recipes:
            route = through_prefix(prefix, endpoint, recipe)
            if divisor is None or count_factor(route) == divisor:
                plans[label, recipe] = route
    return plans


def positional_frontier(source, endpoint, *, mixed_only=False, divisor=None):
    """Retain every nondominated positional route, including ties."""
    plans = positional_plans(source, endpoint, mixed_only=mixed_only, divisor=divisor)
    sizes = {key: vector(endpoint, route.target) for key, route in plans.items()}
    return {key: plans[key] for key in nondominated(sizes)}


def route_frontier(source, endpoint, *, mixed_only=False, divisor=None):
    """Use the sharp direct cube on the complete two-block Subset Sum and Knapsack inputs."""
    if not isinstance(source, CliquePartition):
        raise TypeError('requires a clique partition instance')
    if endpoint in ('subset-sum', 'knapsack') and divisor is None:
        n = source.graph.nvertices
        if min(n, source.threshold) == 2 and 2 * len(source.graph.edges) == n * (n - 1):
            return {('cube', 'exact'): cube_reduction(source, endpoint)}
    return positional_frontier(source, endpoint, mixed_only=mixed_only, divisor=divisor)
