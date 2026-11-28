"""Independent complete witness enumeration of guarded component recoding."""
from itertools import permutations, product
import unittest

from np.model import CNF
from np.reductions import cnf_to_3cnf, count_factor, recover_count
from np.research.component_recoding import isolated_or4_indices, recode_isolated_or4


def assignments(n):
    return product((False, True), repeat=n)


class ComponentRecodingTests(unittest.TestCase):
    def assert_complete_bijection(self, source):
        r = recode_isolated_or4(source)
        sources = {w for w in assignments(source.nvars) if source.accepts(w)}
        targets = {w for w in assignments(r.target.nvars) if r.target.accepts(w)}
        self.assertEqual(r.target.size, r.predicted_size)
        self.assertTrue(r.target.is_3cnf)
        self.assertEqual(r.metadata['source_parameters'], source.parameters)
        self.assertEqual(r.metadata['target_parameters'], r.target.parameters)
        self.assertEqual(count_factor(r), 1)
        self.assertEqual(recover_count(r, len(targets)), len(sources))
        self.assertEqual({r.encode(w) for w in sources}, targets)
        self.assertEqual({r.decode(w) for w in targets}, sources)
        for w in sources:
            self.assertEqual(r.decode(r.encode(w)), w)
        for w in targets:
            self.assertEqual(r.encode(r.decode(w)), w)
        for w in assignments(source.nvars):
            if w not in sources:
                with self.assertRaises(ValueError): r.encode(w)
        for w in assignments(r.target.nvars):
            if w not in targets:
                with self.assertRaises(ValueError): r.decode(w)
        for callback, width in ((r.encode, source.nvars), (r.decode, r.target.nvars)):
            for invalid in ((False,)*(width+1), (0,)*width):
                if invalid == () and width == 0:
                    continue
                with self.assertRaises(ValueError): callback(invalid)
        baseline = cnf_to_3cnf(source).target.size
        savings = r.metadata['baseline_savings']
        self.assertEqual(baseline.variables-r.target.nvars, savings['variables'])
        self.assertEqual(baseline.clauses-r.target.size.clauses, savings['clauses'])
        self.assertEqual(baseline.literals-r.target.size.literals, savings['literals'])
        return r

    def test_all_signed_port_orders(self):
        for ports in permutations(range(1, 5)):
            for signs in product((-1, 1), repeat=4):
                row = tuple(v*s for v, s in zip(ports, signs))
                with self.subTest(row=row):
                    r = self.assert_complete_bijection(CNF(4, (row,)))
                    self.assertEqual(r.metadata['selected_clauses'], (0,))
                    self.assertEqual((r.target.nvars, r.target.size.clauses, r.target.size.literals), (5, 3, 6))

    def test_boundary_library(self):
        cases = [CNF(0, ()), CNF(0, ((),)), CNF(3, ()),
                 CNF(1, ((1,),)), CNF(1, ((1,), (-1,))),
                 CNF(2, ((1, -1, 1, -1),)),
                 CNF(5, ((1, 2, 3, 4),)),
                 CNF(4, ((1, 2, 3, 4), ())),
                 CNF(5, ((1, 2, 3, 4, 5),)),
                 CNF(8, ((-4, 2, -1, 3), (8, -6, 5, -7))),
                 CNF(9, ((1, 2, 3, 4), (5, 6, 7, 8))),
                 CNF(8, ((1, 2, 3, 4), (5, 6, 7, 8), (5,))),
                 CNF(6, ((1, 2, 3, 4), (-5, 6), (5, 6)))]
        for p in cases:
            with self.subTest(problem=p): self.assert_complete_bijection(p)

    def test_shared_repeated_tautological_and_duplicate_rows_fall_back(self):
        cases = [CNF(4, ((1, 2, 3, 4), (1,))),
                 CNF(5, ((1, 2, 3, 4), (-4, 5))),
                 CNF(4, ((1, 2, 3, 4), (1, 2, 3, 4))),
                 CNF(3, ((1, 2, 3, 3),)),
                 CNF(3, ((1, -1, 2, 3),))]
        for p in cases:
            with self.subTest(problem=p):
                self.assertEqual(isolated_or4_indices(p), ())
                self.assertEqual(self.assert_complete_bijection(p).target, cnf_to_3cnf(p).target)

    def test_all_eight_three_variable_clauses_and_every_subset(self):
        rows = [tuple((i+1)*s for i, s in enumerate(signs))
                for signs in product((-1, 1), repeat=3)]
        for mask in range(256):
            p = CNF(3, tuple(row for i, row in enumerate(rows) if mask & (1 << i)))
            self.assert_complete_bijection(p)


if __name__ == '__main__': unittest.main()
