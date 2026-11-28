"""Count-preserving Subset Sum field packing and certified false resolution."""
from np.families.numeric import SubsetSum
from np.families.common import width


def normalize(problem: SubsetSum) -> SubsetSum:
    """Keep indexed choices, unless target > total proves there are no models."""
    if problem.target > sum(problem.items):
        return SubsetSum((), 1, 1, 1)
    return SubsetSum(problem.items, problem.target, width(problem.items), width((problem.target,)))
