"""Cross-check sparse choice extraction, independent matching and proof replay."""
from itertools import combinations, product
import unittest

from np.benchmarks.atlas20.interval import census, matching
from np.native_sat import route
from np.tests import test_native_frontend as front


def choices(domains):
    cols = {}
    rows = []
    n = 0
    for domain in domains:
        row = []
        for j in domain:
            n += 1
            row.append(n)
            cols.setdefault(j, []).append(n)
        rows.append(row)
    for col in cols.values():
        rows.extend([-x, -y] for x,y in combinations(col, 2))
    return n, rows


class Matching(unittest.TestCase):
    def test_all_three_by_three(self):
        for masks in product(range(8), repeat=3):
            graph = [{i for i in range(3) if mask >> i & 1} for mask in masks]
            left, core = matching(graph)
            # Every row either picks a slot or stays unmatched.
            maximum = max(len(set(choice)-{-1}) for choice in product(*(r | {-1} for r in graph)))
            self.assertEqual(len(left), maximum)
            self.assertEqual(len(set(left.values())), maximum)
            self.assertTrue(all(j in graph[i] for i,j in left.items()))
            self.assertEqual(3-maximum, len(core)-len(set().union(*(graph[i] for i in core))))
        self.assertEqual(matching([]), ({}, set()))

    def test_pure_slack(self):
        _, rows = choices([[0], range(3), range(3), range(3)])
        d = census(rows + [[-11, -1], [-11, -2]])
        self.assertEqual((d["matched"], d["matched_without_units"], d["pure_cover"]), (3,3,True))
        deleted = census(rows + [[-11,-1], [-11,-2]], deletions=True)
        self.assertEqual((deleted["deletions"],deleted["units"]), (4,1))
        self.assertFalse(census(rows + [[-11,-1], [11,-2]])["pure_cover"])
        with self.assertRaises(ValueError):
            census(rows + [[-1,12,13]])


@unittest.skipUnless(route.FRONT.is_file(), "build the frontend first")
class SparseProof(unittest.TestCase):
    checked = front.FrontTests.checked
    flags = ("--no-graph", "--no-affine")

    def test_required_slot(self):
        n, rows = choices([[0], range(3), range(3), range(3)])
        for seed in range(4):
            data = front.encode(n+1, rows + [rows[-1], [-11,-1]], seed=seed)
            st = self.checked(data, 20, lrat=seed%2 == 0, args=self.flags)
            self.assertEqual((st["path"], st["groups"], st["hall"]), ("component-hall","4","4"))
            self.assertGreater(int(st["sparse_cells"]), 0)
        self.checked(data, 0, args=(*self.flags, "--no-hall"))
        self.checked(front.encode(n, rows[1:]), 0, args=self.flags)

    def test_missing_pair_and_duplicates(self):
        n, rows = choices([[0], range(3), range(3), range(3)])
        rows.remove([-1, -2])
        rows.extend([[-1,-5], [-5,-1], [-1,-5]])
        # The first two rows can share column 0. Duplicates cannot
        # substitute for the missing edge, even if degrees look high.
        with self.assertRaises(ValueError):
            census(rows)
        self.checked(front.encode(n, rows, seed=3), 0, args=self.flags)

    def test_nonclique_and_unused_rows(self):
        n, rows = choices([range(3), range(3,6), *([range(6)]*5), [6,7,8]])
        d = census(rows)
        self.assertEqual((d["missing_pairs"], d["slots"], d["matched"]), (1,6,7))
        st = self.checked(front.encode(n, rows, seed=6), 20, args=self.flags)
        self.assertEqual((st["path"],st["hall"]), ("component-hall","7"))

    def test_wide_rows(self):
        # Sparse 66 x 65. One wide row competes with 65 forced slots.
        n, rows = choices([[i] for i in range(65)]+[range(65)])
        st = self.checked(front.encode(n, rows, seed=18), 20, args=self.flags)
        self.assertEqual((st["hall"],st["sparse_cells"],st["proof_steps"]), ("66","0","65"))
        self.checked(front.encode(n, rows[1:]), 0, args=self.flags)
