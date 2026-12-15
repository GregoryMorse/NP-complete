"""Independently exercise the seven spanning targets and their admission checks."""
from itertools import permutations
import json
import unittest
from unittest.mock import patch

from np.families.paths import STPath
from np.families.walks import LongestWalk
from np.graphs import Graph
from np.optimality.atlas_routes import cover_components
from np.research.atlas.covers import verify
from np.research.atlas.terminal import optimize
from np.rubin import HamiltonianPath


class PermutationCovers(unittest.TestCase):
    def test_subtours_survive(self):
        # The bridge cannot belong to any permutation. Both two-cycles can.
        g = Graph(4, ((0, 1), (1, 0), (1, 2), (2, 3), (3, 2)))
        q = optimize(g, 'directed-hamiltonian-cycle')
        self.assertEqual(q.edges, ((0, 1), (1, 0), (2, 3), (3, 2)))
        self.assertFalse(any(q.accepts(w) for w in permutations(range(4))))
        self.assertEqual(verify.matching_oracle(verify.packet('directed-hamiltonian-cycle', g)),
                         (1, list(q.edges)))

    def test_endpoints(self):
        g = Graph(3, tuple(permutations(range(3), 2)))
        kind = 'st-directed-hamiltonian-path'
        self.assertEqual(optimize(STPath(g, 0, 2), kind).graph.edges, ((0, 1), (1, 2)))
        # A coincident endpoint closes one cycle through the dummy. A
        # separate two-cycle remains even though no spanning path works.
        self.assertEqual(optimize(STPath(g, 0, 0), kind).graph.edges, ((1, 2), (2, 1)))
        self.assertTrue(optimize(STPath(Graph(1, ()), 0, 0), kind).accepts((0,)))

    def test_empty_and_short(self):
        g = Graph(0, (), False)
        self.assertTrue(optimize(HamiltonianPath(g), 'undirected-hamiltonian-path').accepts(()))
        self.assertFalse(optimize(LongestWalk(g, 0, 'longest-path'), 'longest-path').accepts(()))
        g = Graph(3, ((0, 1),), False)
        with self.assertRaises(ValueError):
            optimize(LongestWalk(g, 2, 'longest-path'), 'longest-path')
        # Even with an infeasible threshold, the dummy can pair with 2
        # while 0 and 1 form their own two-cycle.
        out = optimize(LongestWalk(g, 4, 'longest-path'), 'longest-path')
        self.assertEqual(out.graph.edges, ((0, 1),))
        self.assertFalse(any(out.accepts(w) for w in permutations(range(3))))

    def test_oracle(self):
        # Cross-check the subset recursion by enumerating every permutation
        # of every 3 by 3 Boolean matrix, including loops.
        for mask in range(512):
            rows = [(mask >> (3*i)) & 7 for i in range(3)]
            fits = [p for p in permutations(range(3)) if all(rows[i] >> p[i] & 1 for i in range(3))]
            arcs = sorted({edge for p in fits for edge in enumerate(p)})
            self.assertEqual(verify.matching_oracle((1, 0, 0, 0, *rows)), (len(fits), arcs))

    def test_admission(self):
        component, = cover_components()
        self.assertEqual(component['id'], 'computed-permutation-covers')
        rows = component['scoped_route_cells']
        self.assertEqual(len({(r['source'], r['target']) for r in rows}), 25)
        self.assertEqual(len({r['target'] for r in rows}), 7)
        self.assertFalse(component['full_route_optimality'])
        report = json.loads((verify.ROOT/verify.RECEIPT).read_bytes())
        self.assertEqual(set(report['audited_declarations']), set(verify.DECLARATIONS))
        self.assertLess(report['peak_job_commit_bytes'], 2*1024**3)
        with patch('np.optimality.proof_reuse.current_focused_receipt', return_value=report):
            report['replay']['programs'] -= 1
            self.assertEqual(cover_components(), [])
            report['replay']['programs'] += 1
            report['sha256'].pop('research/atlas/covers/CoverSupport.lean')
            self.assertEqual(cover_components(), [])


if __name__ == '__main__':
    unittest.main()
