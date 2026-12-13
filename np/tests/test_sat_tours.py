"""Independent counts for small-component and general exact tour reductions."""

from itertools import product
import json
import unittest

from np.atlas.convert import convert
from np.graphs import cycles
from np.model import CNF
from np.research.hamiltonian_ports.components import DHC, DHP, component_tables, sat_tour
from np.research.hamiltonian_ports.tiny import minimum_three
from np.rubin import paths


class SatTourTests(unittest.TestCase):
    def assert_bijection(self, p, components=True):
        models = {word for word in product((False, True), repeat=p.nvars) if p.accepts(word)}
        for dst, enumerate_tours in ((DHC, cycles), (DHP, paths)):
            r = sat_tour(p, source_id='3sat' if p.is_3cnf else 'sat', target_id=dst,
                         components=components)
            tours = list(enumerate_tours(r.target))
            self.assertEqual(len(models), len(tours), (p, dst))
            self.assertEqual({r.encode(word) for word in models}, set(tours))
            self.assertEqual({r.decode(y) for y in tours}, models)
            self.assertEqual(r.predicted_size, r.target.size)

    def test_all_subsets_of_eight_ternary_clauses(self):
        clauses = list(product((1, -1), (2, -2), (3, -3)))
        for mask in range(256):
            p = CNF(3, tuple(c for i, c in enumerate(clauses) if mask & (1 << i)))
            self.assert_bijection(p)

    def test_boundary_and_signed_inputs(self):
        for p in (CNF(0, ()), CNF(0, ((),)), CNF(1, ()), CNF(1, ((1,),)),
                  CNF(1, ((-1,), (1,))), CNF(2, ((1, -2),)), CNF(2, ((1, -1, 1),)),
                  CNF(2, ((1, -2), (-1, 2))), CNF(3, ((1, -2, 3), (-1, 2))),
                  CNF(3, ((1, 1), (), (2,))), CNF(3, ((1, -2, 3, 1),))):
            for components in (False, True):
                self.assert_bijection(p, components)

    def test_independent_blocks_and_free_variables(self):
        # Merge groups with out-of-order labels. Include one singleton and one free variable.
        p = CNF(6, ((4, 2), (5, 3), (-3, 1), (-4,), (2,)))
        self.assert_bijection(p)
        self.assert_bijection(CNF(5, ((1, 2), (-4, -5))))
        self.assert_bijection(CNF(5, ((1,), (3, 4), (-1,))))
        large = CNF(128, ())
        for dst in (DHC, DHP):
            r = sat_tour(large, source_id='sat', target_id=dst)
            self.assertEqual(r.metadata['sizes'], [2] * 128)
            self.assertEqual(r.predicted_size.vertices, 256 + int(dst == DHC))
            bits = (False, True) * 64
            self.assertEqual(r.decode(r.encode(bits)), bits)

    def test_fallback_is_triggered_by_component_order_not_clause_width(self):
        for p in (CNF(4, ((1, 2), (3, 4), (-3, 2))), CNF(4, ((1, -2, 3, 4),))):
            self.assertIsNone(component_tables(p))
            self.assert_bijection(p)
            for dst in (DHC, DHP):
                r = sat_tour(p, source_id='sat', target_id=dst)
                self.assertEqual(r.metadata['strategy'], 'terminal')
        with self.assertRaises(ValueError):
            sat_tour(p, source_id='3sat', target_id=DHC)

    def test_binary_instance_minimum(self):
        self.assertEqual(minimum_three(True), (4, 9, 4166))
        self.assertEqual(minimum_three(False), (3, 3, 70))

    def test_converter_budget_and_round_trip(self):
        for kind in ('port', 'rings'):
            req = dict(source='3sat', target=DHP, steps=[f'AT-{kind}-3sat-dhp'])
            with self.assertRaisesRegex(ValueError, 'browser limit'):
                convert(dict(req, text='p cnf 60000 0'))
            output = json.loads(convert(dict(req, text='p cnf 2 1\n1 -2 0')))
            self.assertEqual(output['stages'][-1]['count'], '3')
            self.assertEqual(output['factors'], ['1'])
