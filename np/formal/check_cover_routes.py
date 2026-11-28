"""Replay the Exact Cover routes with the existing typed route checker."""

from itertools import islice

from np.classic import ExactCover
from np.formal.check_csp_routes import check_profiles, validate_generation
from np.formal.check_subset_destinations import samples as earlier_samples
from np.routing import route_registry

from np.formal.generate_cover_routes import NAMESPACE, SAMPLE_COUNTS, generate, routes_with_cover


SAMPLES = (
    (0, ()), (0, ((), ())), (1, ()), (1, ((0,), (0,), ())),
    (2, ((0,), (1,), (0, 1))), (3, ((0, 1), (0, 2), (1, 2))),
)


def samples(source):
    if source == 'exact-cover':
        return (ExactCover(u, rows) for u, rows in SAMPLES)
    if source in SAMPLE_COUNTS:
        return islice(earlier_samples(source), SAMPLE_COUNTS[source])
    return earlier_samples(source)


def replay(output):
    return check_profiles(output, routes_with_cover(route_registry()), samples)


def check_generation(root, audited):
    return validate_generation(root, audited, generate, f'ExactCover/{NAMESPACE}.lean',
                               'ExactCoverRouteFixtures.lean', NAMESPACE)
