import unittest
from itertools import combinations

from np.families.cuts import MaxCut
from np.formal.check_csp_routes import accepted
from np.graphs import Graph
from np.reductions import count_factor, decode_with_tag, encode_with_tag, recover_count
from np.registry import build_reduction
from np.research.cuts.division import odd_clique_division
from np.research.cuts.division_routes import build_guarded_route
from np.routing import build_route


def clique(n, active, threshold):
    return MaxCut(Graph(n, tuple(combinations(active, 2)), False), threshold)


class CutDivisionTests(unittest.TestCase):
    def test_complete_witness_sets_and_integer_count(self):
        cases = (
            (clique(3, range(3), 1), 3, 3),
            (clique(4, (1, 2, 3), 1), 3, 6),
            (clique(5, range(5), 5), 7, 10),
        )
        for source, factor, ncuts in cases:
            with self.subTest(source=source):
                exact = build_reduction("K25-cut-ilp", source)
                tagged = odd_clique_division(source)
                self.assertEqual(count_factor(tagged), factor)
                self.assertEqual(tagged.predicted_size, tagged.target.size)
                self.assertLess(tagged.target.parameters["integer_payload_bits"],
                                exact.target.parameters["integer_payload_bits"])
                source_words = set(accepted(source))
                self.assertEqual(len(source_words), ncuts)
                self.assertEqual(set(accepted(exact.target)), {exact.encode(w) for w in source_words})
                emitted = set()
                for w in source_words:
                    for tag in range(factor):
                        z = encode_with_tag(tagged, w, tag)
                        self.assertEqual(decode_with_tag(tagged, z), (w, tag))
                        self.assertEqual(tagged.decode(z), w)
                        emitted.add(z)
                self.assertEqual(emitted, set(accepted(tagged.target)))
                self.assertEqual(recover_count(tagged, len(emitted)), ncuts)
                self.assertEqual(len(emitted), factor * ncuts)

    def test_scope_and_larger_tagged_family(self):
        with self.assertRaises(ValueError):
            odd_clique_division(clique(4, range(4), 3))
        with self.assertRaises(ValueError):
            odd_clique_division(clique(3, range(3), 0))
        disjoint = MaxCut(Graph(5, ((0, 1), (0, 2), (1, 2), (3, 4)), False), 1)
        with self.assertRaises(ValueError):
            odd_clique_division(disjoint)
        source = clique(9, range(1, 8), 11)
        tagged = odd_clique_division(source)
        self.assertEqual(count_factor(tagged), 13)
        for w in accepted(source):
            for tag in range(13):
                z = encode_with_tag(tagged, w, tag)
                self.assertEqual(decode_with_tag(tagged, z), (w, tag))

    def test_guarded_route_preserves_tags_and_exact_reference(self):
        source = clique(3, range(3), 1)
        name = "odd-clique-division-sat"
        route = build_guarded_route(name, source)
        self.assertEqual(route.metadata["factor_trace"], [3, 1])
        self.assertEqual(route.predicted_size, route.target.size)
        source_words = set(accepted(source))
        target_words = set(accepted(route.target))
        self.assertEqual(len(target_words), 3 * len(source_words))
        for side in source_words:
            self.assertEqual(route.encode(side), encode_with_tag(route, side, 0))
            for tag in range(3):
                image = encode_with_tag(route, side, tag)
                self.assertIn(image, target_words)
                self.assertEqual(decode_with_tag(route, image), (side, tag))

        rejected = clique(3, range(3), 0)
        with self.assertRaises(ValueError):
            build_guarded_route(name, rejected)
        exact = build_route(route.metadata["reference_route"], rejected)
        self.assertEqual(count_factor(exact), 1)
        self.assertEqual(recover_count(exact, len(list(accepted(exact.target)))),
                         len(list(accepted(rejected))))


if __name__ == "__main__":
    unittest.main()
