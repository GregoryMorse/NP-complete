"""Regenerate the small counted polarity tradeoff and failed-prefix cases."""
from itertools import combinations
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT.parent))
from np.classic import VertexSubset, brute_witnesses
from np.graphs import Graph
from np.testing.fixtures import encode_instance


def main():
    complete = lambda n: tuple(combinations(range(n), 2))
    groups = [
        ('polarity-field-tradeoff', 5, [
            ('vertex-cover', (), 1, 6), ('independent-set', (), 4, 6), ('clique', complete(5), 4, 6)],
         'The exact payload and unit-RHS forms have incomparable signed fields (1,3) and (2,1).'),
        ('prefix-suboptimal', 3, [
            ('vertex-cover', ((0, 1),), 2, 5), ('independent-set', ((0, 1), (1, 2)), 1, 4),
            ('clique', ((0, 2),), 1, 4)],
         'The prefix mask needs a two-bit RHS although another mask attains one bit on this same positive instance.'),
        ('polarity-two-bit-lower-bound', 3, [
            ('vertex-cover', complete(3), 2, 3), ('independent-set', complete(3), 1, 3), ('clique', (), 1, 3)],
         'No mask has a one-bit RHS; the two-bit construction attains the proved fixed-row class minimum.'),
        ('polarity-collapsed-frontier', 4, [
            ('vertex-cover', (), 3, 15), ('independent-set', (), 1, 15), ('clique', complete(4), 1, 15)],
         'At one-unit gap the all-negative row has both fields one bit, so both named encodings coincide.'),
    ]
    counter=json.loads((ROOT/'research/polarity_followup/positive_greedy_counterexample.json').read_text(encoding='utf-8'))
    graph=tuple(map(tuple,counter['source']['edges']))
    groups.append(('checked-greedy-suboptimal',13,[
        ('vertex-cover',graph,7,28),('independent-set',graph,6,28),
        ('clique',tuple(e for e in complete(13) if e not in graph),6,28)],
        'Both minimum-degree label tie orders miss the one-bit mask. A seven-vertex independent witness and seven clique classes certify the exact conflict-graph independence number; all domains retain 28 ordinary solutions.'))
    rows = []
    for role, n, specifications, description in groups:
        for kind, edges, k, expected in specifications:
            problem = VertexSubset(Graph(n, edges, False), k, kind)
            if len(tuple(brute_witnesses(problem))) != expected:
                raise AssertionError('independent tiny subset count changed')
            rows.append(dict(id=kind+'/'+role, problem=kind, instance=encode_instance(problem),
                expected_count=expected, roles=[role], categories=['positive', 'regression', 'polarity'],
                provenance=dict(kind='project-derived', description=description+' No external exercise text copied.')))
    path = ROOT/'fixtures/ilp_polarity.json'
    path.write_text(json.dumps(dict(schema_version=1, family='linear', cases=rows), indent=2)+'\n', encoding='utf-8')
    print('Wrote', len(rows), 'counted reusable polarity cases')


if __name__ == '__main__':
    main()
