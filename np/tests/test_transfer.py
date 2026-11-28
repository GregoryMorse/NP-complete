import itertools
import unittest

from np import CNF, cnf_to_3cnf
from np.oracles import brute_models


class PrefixGadgetTransferTests(unittest.TestCase):
    def test_truth_table_pullbacks_and_disjoint_branch_partition(self):
        source = CNF(4, ((1, 2, 3, 4),))
        reduction = cnf_to_3cnf(source)
        true_branch = set()
        false_branch = set()
        for bits in itertools.product((False, True), repeat=4):
            a, b, c, d = bits
            target = bits + (a or b,)
            self.assertEqual(source.accepts(bits), reduction.target.accepts(target))
            self.assertEqual(target[4], a or b)
            self.assertEqual(not target[4], not a and not b)
            self.assertEqual(not target[4] or c, (not a or c) and (not b or c))
            if source.accepts(bits):
                (true_branch if target[4] else false_branch).add(bits)
        self.assertEqual((len(true_branch), len(false_branch)), (12, 3))
        self.assertFalse(true_branch & false_branch)
        self.assertEqual(true_branch | false_branch, set(brute_models(source)))
        # No source assignment cube represents the disjunctive z=True branch.
        for partial in itertools.product((None, False, True), repeat=4):
            cube = {bits for bits in brute_models(source)
                    if all(value is None or bits[i] == value for i, value in enumerate(partial))}
            self.assertNotEqual(cube, true_branch)

    def test_all_243_target_partial_contexts_commute_with_bijection(self):
        source = CNF(4, ((1, 2, 3, 4),))
        reduction = cnf_to_3cnf(source)
        source_models = set(brute_models(source))
        target_models = set(brute_models(reduction.target))
        for partial in itertools.product((None, False, True), repeat=5):
            def compatible(bits):
                return all(value is None or bits[i] == value for i, value in enumerate(partial))
            pullback = {bits for bits in source_models if compatible(reduction.encode(bits))}
            decoded = {reduction.decode(bits) for bits in target_models if compatible(bits)}
            self.assertEqual(pullback, decoded)


if __name__ == "__main__":
    unittest.main()
