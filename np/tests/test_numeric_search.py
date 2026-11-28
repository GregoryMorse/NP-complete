"""Native arithmetic pruning agrees with independent indexed-subset oracles."""

import itertools as it
import unittest

from np.families.numeric import Knapsack, Partition, SubsetSum
from np.lab import count, models, oracle_models


class NumericSearchTests(unittest.TestCase):
    def test_every_two_item_knapsack_including_equalities_and_free_completions(self):
        for n in range(3):
            for weights in it.product(range(3), repeat=n):
                for profits in it.product(range(3), repeat=n):
                    for capacity in range(sum(weights) + 2):
                        for goal in range(sum(profits) + 2):
                            p = Knapsack(weights, profits, capacity, goal, 2, 2, 3, 3)
                            expected = set(oracle_models(p))
                            actual = list(models(p))
                            self.assertEqual(len(actual), len(set(actual)))
                            self.assertEqual(set(actual), expected)
                            self.assertEqual(count(p), len(expected))

    def test_large_radix_gcd_zero_items_and_index_order(self):
        # Sorting is private: emitted bits still refer to the input positions.
        for items, target in (((1, 64, 0, 2), 65), ((12, 18, 0, 6), 13)):
            p = SubsetSum(items, target, 7, 7)
            self.assertEqual(set(models(p)), set(oracle_models(p)))
            self.assertEqual(count(p), len(set(oracle_models(p))))
        self.assertEqual(count(SubsetSum((0,) * 100, 0, 1, 1)), 1 << 100)
        self.assertEqual(
            count(Knapsack((0,) * 100, (0,) * 100, 0, 0, 1, 1, 1, 1)), 1 << 100
        )
        items = tuple(1 << i for i in range(100))
        target = sum(items[::3])
        p = SubsetSum(items, target, 100, 100)
        self.assertEqual(count(p), 1)
        self.assertEqual(list(models(p)), [tuple(i % 3 == 0 for i in range(100))])
        self.assertEqual(count(Partition((), 1)), 1)


if __name__ == "__main__":
    unittest.main()
