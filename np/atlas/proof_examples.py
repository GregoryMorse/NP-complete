"""Small additional demonstrations for the typed final-stage proofs.

Keep these teaching examples separate from the comparison-index fixtures.
The browser imports the traces into the same viewer and export tools.
"""

from np.families.boolean import TripleFormula
from np.families.color_lists import ListColoring3, Precoloring3
from np.families.numeric import Partition
from np.families.set_matching import PerfectThreeMatching
from np.graphs import Graph
from np.lab import oracle_models


def sample(route):
    family = route['terminal']
    if family in ('capacity', 'conflicts'):
        return 'Two perfect matchings', PerfectThreeMatching(
            2, ((0, 0, 0), (1, 1, 1), (0, 1, 0), (1, 0, 1)))
    if family == 'colors':
        g = Graph(3, ((0, 1), (0, 2)), False)
        if route['source'] == 'precoloring-extension-3':
            return 'Disjoint pinned colors', Precoloring3(g, ((0, 0), (1, 1)))
        if route['source'] == 'list-3-coloring':
            return 'Reuse a fixed color', ListColoring3(g, ((0,), (1,), (1, 2)))
    if family == 'triples':
        key = route['source']
        if key == 'positive-nae-3sat':
            return 'Two orders, one NAE test', TripleFormula(3, ((1, 2, 3), (3, 1, 2)), key)
        return 'Repeated literal and row', TripleFormula(2, ((1, 1, 2), (2, 1, 1)), key)
    if family == 'amounts' and route['source'] == 'partition':
        return 'Divide by six', Partition((6, 6, 12, 12), 4)


def examples(routes):
    from np.atlas.build import Pool
    from np.testing.fixtures import decode_instance
    import json

    pool = Pool()
    traces = {}
    for route in routes:
        if not any(k.startswith('computed-interface-') for k in route['compared']):
            continue
        fixture = sample(route)
        if fixture is None:
            continue
        name, p = fixture
        t = pool.trace(route, pool.start(route['source'], p), required=True)
        for i in t['path']:
            node = pool.nodes[i]
            q = decode_instance(json.loads(node['instance']))
            words = set(oracle_models(q))
            assert len(words) == int(node['count']) and words == set(node['witnesses'])
        traces[route['id']] = dict(name=name, trace=t)
    return dict(nodes=pool.nodes, traces=traces)
