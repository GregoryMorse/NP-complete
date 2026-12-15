"""Independent semantic and proof-admission checks for the four set rules."""

from itertools import product
import json
import unittest
from unittest.mock import patch

from np.classic import ExactCover
from np.families.set_matching import SetPacking
from np.optimality.atlas_routes import set_components
from np.research.atlas.sets import verify
from np.research.atlas.terminal import optimize
from np.set_cover import BoundedSetSystem


class SetMinimumTests(unittest.TestCase):
    def compare(self, p, kind, expected):
        q = optimize(p, kind)
        self.assertEqual(q, expected)
        self.assertEqual(optimize(q, kind), q)
        n = p.parameters['witness_bits']
        self.assertEqual(n, q.parameters['witness_bits'])
        words = list(product((False, True), repeat=n))
        original = [word for word in words if p.accepts(word)]
        self.assertEqual(original, [word for word in words if q.accepts(word)])
        return len(original)

    def test_equal_choices_are_distinct(self):
        p = ExactCover(3, ((0, 1, 2), (0, 1, 2), ()))
        self.assertEqual(self.compare(p, 'exact-cover', ExactCover(1, ((0,), (0,), ()))), 4)
        # Exact cover must also retain a strict superset. Dropping it
        # would allow both sets to be selected.
        p = ExactCover(2, ((0, 1), (1,)))
        self.assertEqual(self.compare(p, 'exact-cover', p), 1)

    def test_reverse_inclusion(self):
        # Supports {0}, {0,1}, {0,1,2}, {}. A singleton and the empty
        # support create no packing conflicts. The largest covers all pairs.
        rows = ((0, 1, 2), (1, 2), (2,))
        for k, count in ((-1, 4), (1, 3), (2, 0), (4, 0)):
            self.assertEqual(self.compare(SetPacking(4, rows, k), 'set-packing',
                                          SetPacking(1, ((0,), (0,), (0,)), k)), count)
        self.assertEqual(self.compare(SetPacking(2, ((0,), (1,)), 1), 'set-packing',
                                      SetPacking(0, ((), ()), 1)), 3)

    def test_cover_and_dual(self):
        for k, count in ((-1, 0), (0, 0), (1, 1), (2, 2), (3, 2)):
            self.assertEqual(self.compare(BoundedSetSystem(2, ((0, 1), (1,)), k), 'set-cover',
                                          BoundedSetSystem(1, ((0,), ()), k)), count)
            def dual(rows):
                return BoundedSetSystem(2, rows, k, 'hitting-set')
            self.assertEqual(self.compare(dual(((0,), (0, 1))), 'hitting-set', dual(((0,),))), count)
        p = BoundedSetSystem(2, ((0,),), 1)
        self.assertEqual(self.compare(p, 'set-cover', BoundedSetSystem(1, ((),), 1)), 0)

    def test_atlas_clients(self):
        profiles = list(verify.terminal_inputs())
        self.assertEqual(len(profiles), 30)
        for row, q in profiles:
            kind = row['target']
            self.assertEqual(sorted(verify.groups(kind, optimize(q, kind))),
                             verify.expected(kind, verify.groups(kind, q)))

    def test_admission(self):
        component, = set_components()
        self.assertEqual(component['id'], 'computed-set-obligations')
        rows = component['scoped_route_cells']
        self.assertEqual(len({(r['source'], r['target']) for r in rows}), 10)
        self.assertEqual({r['target'] for r in rows}, set(verify.KINDS))
        self.assertFalse(component['full_route_optimality'])
        report = json.loads((verify.ROOT/verify.RECEIPT).read_bytes())
        self.assertEqual(set(report['audited_declarations']), set(verify.DECLARATIONS))
        self.assertLess(report['peak_job_commit_bytes'], 2*1024**3)
        with patch('np.optimality.proof_reuse.current_focused_receipt', return_value=report):
            report['replay']['words'] -= 1
            self.assertEqual(set_components(), [])
            report['replay']['words'] += 1
            report['sha256'].pop('research/atlas/sets/SetMaps.lean')
            self.assertEqual(set_components(), [])


if __name__ == '__main__':
    unittest.main()
