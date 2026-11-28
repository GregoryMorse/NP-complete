"""Measure endpoint savings on the registered graph-map route fixtures."""

from collections import Counter
import json

from np.formal.check_csp_graph_maps import route_samples
from np.formal.generate_graph_map_routes import graph_map_routes
from np.registry import build_reduction
from np.research.graph_mapping_attachments import indexed_reference
from np.routing import route_registry


def compare():
    stats = Counter()
    for route in graph_map_routes(route_registry()):
        prefix, last = route["steps"][:-1], route["steps"][-1]
        if not last.startswith("GM05E-"):
            continue
        assert all(not step.startswith("GM05E-") for step in prefix)
        stats["routes_with_shared_target"] += 1
        strictly_smaller = False
        for source in route_samples(route["source"]):
            intermediate = source
            for step in prefix:
                intermediate = build_reduction(step, intermediate).target
            shared = build_reduction(last, intermediate).target
            indexed, _ = indexed_reference(intermediate, route["target"])
            saved = indexed.pattern.nvertices - shared.pattern.nvertices
            assert saved >= 0
            for old, new in ((indexed.pattern, shared.pattern), (indexed.host, shared.host)):
                assert old.nvertices - new.nvertices == len(old.edges) - len(new.edges) == saved
            stats["shared_target_profiles"] += 1
            stats["strict_profiles"] += saved > 0
            stats["anchor_savings_total_each_graph"] += saved
            stats["anchor_savings_max_each_graph"] = max(stats["anchor_savings_max_each_graph"], saved)
            strictly_smaller |= saved > 0
        stats["routes_with_strict_sample"] += strictly_smaller
    return dict(stats)


if __name__ == "__main__":
    print(json.dumps(compare(), indent=2))
