"""Check the direct three-port comparison independently of the route ledger."""

from itertools import permutations, product
import unittest

from np.model import CNF
from np.optimality.proof_reuse import current_focused_receipt
from np.research.color_path import routes, terminal, verify_terminal as audit
from np.tests.test_color_path import inventory, sources


class TerminalTests(unittest.TestCase):
    def test_tables(self):
        for mode, _, counts in audit.CASES:
            bad, n, edges = terminal.construction(mode)
            self.assertEqual(terminal.inventory(n, edges), counts)
            self.assertEqual([r for r, k in zip(terminal.ROWS, counts) if not k], [bad])
            if mode == 'decision':
                self.assertEqual(set(counts), {0, 1, 2, 3, 4, 5})
            # Duplicating edges or including an always-true contact among
            # supplied colors has no effect on a single row.
            repeated = edges + tuple((j, i) for i, j in edges) + ((0, 1), (2, 3))
            self.assertEqual(terminal.inventory(n, repeated), counts)
        with self.assertRaises(ValueError):
            terminal.construction('invalid')

    def test_sparse_private_vertex(self):
        _, n, edges = terminal.construction('exact')
        counts = terminal.inventory(n, edges)
        for neighbors in ((), (3,), (6,), (4, 5), (0, 1), (5, 6), (7, 9)):
            graph = edges + tuple((i, 6+n) for i in neighbors)
            fresh = terminal.inventory(n+1, graph)
            if len(neighbors) < 2:
                self.assertEqual(fresh, tuple(c * (3-len(neighbors)) for c in counts))
            else:
                self.assertEqual(tuple(map(bool, fresh)), tuple(map(bool, counts)))
                if neighbors == (4, 5):
                    self.assertEqual(set(fresh), {0, 1, 2})

    def test_compiler_agrees_on_every_distinct_ternary_clause(self):
        for order, signs in product(permutations((1, 2, 3)), terminal.ROWS):
            literals = tuple((-v if neg else v) for v, neg in zip(order, signs))
            p = CNF(3, (literals,))
            # Port 5 is the first literal's complement. The two updates
            # consume port 4 and then port 3. Entries 6..9 map the path.
            rename = (0, 1, 2, 2+order[2], 2+order[1], 2+order[0], 7, 8, 6, 9, 10)
            for mode, factor in (('exact', 1), ('strict_division', 3)):
                r = routes.build(p, contract=mode, source_id='3sat')
                _, n, edges = terminal.construction(mode)
                self.assertEqual(r.target.graph.nvertices, 6+n)
                mapped = {tuple(sorted((rename[i], rename[j]))) for i, j in edges}
                self.assertEqual(set(r.target.graph.edges), mapped | {(2, i) for i in (3, 4, 5)})
                inventory(r, sources(p), factor)

    def test_certificate_scope(self):
        receipt = current_focused_receipt(audit.RECEIPT, audit.DECLARATIONS)
        self.assertIsNotNone(receipt)
        self.assertEqual(receipt['kernel_minima'],
                         dict(decision=dict(private=4, edges=9), exact=dict(private=4)))
        self.assertEqual(receipt['kernel_open'], ['TernaryColor.CheckFour', 'TernaryColor.CheckFive'])
        checks = receipt['independent_checks']
        self.assertEqual(len(checks['unsatisfiable']), 8)
        self.assertEqual([(g['orbits'], g['labeled']) for g in checks['nonuniform_five_vertex_graphs']],
                         [(27, 3240), (15, 1800)])
        self.assertEqual(sum(m.get('augmentations', 0) for m in checks['census'].values()), 2604)
        self.assertEqual(len(checks['census']), 10)
        for mode, _, counts in audit.CASES:
            self.assertEqual(receipt['graphs'][mode]['counts'], list(counts))


if __name__ == '__main__':
    unittest.main()
