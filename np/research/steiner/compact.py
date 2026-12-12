"""The uniform-penalty Steiner variant certified by SteinerBridge.lean."""

from dataclasses import replace

from np.families.common import width
from np.transforms.steiner import exact_to_steiner


def reweight(target, universe, penalty):
    """Keep the edge tape and exact cost of each root edge."""
    weights = tuple(
        weight if a == 0 else penalty
        for (a, _), weight in zip(target.graph.edges, target.weights, strict=True)
    )
    budget = universe * (penalty + 1)
    return replace(target, weights=weights, budget=budget,
                   weight_bits=width(weights), budget_bits=width((budget,)))


def compact_exact_to_steiner(source):
    """Preserve both raw witness codecs using the minimum universal penalty."""
    baseline = exact_to_steiner(source)
    target = reweight(baseline.target, source.universe, source.universe)
    return replace(baseline, id='compact_exact_to_steiner', target=target,
                   predicted_size=target.size, metadata=None)
