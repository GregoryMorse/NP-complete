"""Architectural guardrails for family code and truthful source-record states."""

import ast
import hashlib
import json
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


class FamilyLayoutTests(unittest.TestCase):
    def test_rank_numbered_compatibility_modules_have_no_implementations(self):
        for name in ("domains25.py", "reductions25.py", "verifier25.py", "sizes25.py"):
            tree = ast.parse((ROOT / name).read_text(encoding="utf-8"))
            self.assertTrue(
                all(
                    isinstance(node, (ast.Import, ast.ImportFrom, ast.Expr, ast.Assign))
                    for node in tree.body
                ),
                name,
            )
        from np.domains25 import SubsetSum as legacy_model
        from np.families.numeric import SubsetSum
        from np.reductions25 import sat_to_subset_sum as legacy_transform
        from np.transforms.numeric import sat_to_subset_sum

        self.assertIs(legacy_model, SubsetSum)
        self.assertIs(legacy_transform, sat_to_subset_sum)

    def test_all_source_records_have_family_work_states_without_alias_promotion(self):
        data = json.loads((ROOT / "family_inventory.json").read_text(encoding="utf-8"))
        expected=json.loads((ROOT/"inventory_summary.json").read_text(encoding="utf-8"))["source_records"]
        self.assertEqual(len(data["records"]), expected)
        self.assertEqual(len({r["record_id"] for r in data["records"]}), expected)
        self.assertGreaterEqual(data["implemented_canonical_relations"], 30)
        for row in data["records"]:
            self.assertTrue(row["family"] and row["source_url"])
            if row["status"] == "implemented_canonical_relation":
                self.assertIsNotNone(row["rank"])
            if row["candidate_aliases"]:
                self.assertFalse(row["alias_equivalence_proved"])

    def test_saved_boolean_family_verification_matches_algorithm_sources(self):
        evidence = json.loads(
            (ROOT / "results/family_boolean.json").read_text(encoding="utf-8")
        )
        self.assertTrue(evidence["successful"])
        self.assertGreaterEqual(evidence["tests_run"], 7)
        for name, digest in evidence["sha256"].items():
            self.assertEqual(
                hashlib.sha256((ROOT / name).read_bytes()).hexdigest(), digest, name
            )

    def test_saved_constraint_family_verification_matches_algorithm_sources(self):
        evidence = json.loads(
            (ROOT / "results/family_constraints.json").read_text(encoding="utf-8")
        )
        self.assertTrue(evidence["successful"])
        self.assertGreaterEqual(evidence["tests_run"], 8)
        for name, digest in evidence["sha256"].items():
            self.assertEqual(
                hashlib.sha256((ROOT / name).read_bytes()).hexdigest(), digest, name
            )

    def test_saved_graph_map_verification_and_exact_relation_conventions(self):
        evidence = json.loads(
            (ROOT / "results/family_graph_maps.json").read_text(encoding="utf-8")
        )
        self.assertTrue(evidence["successful"])
        self.assertGreaterEqual(evidence["tests_run"], 17)
        for name, digest in evidence["sha256"].items():
            self.assertEqual(
                hashlib.sha256((ROOT / name).read_bytes()).hexdigest(), digest, name
            )
        data = json.loads((ROOT / "reductions.json").read_text(encoding="utf-8"))
        for kind in (
            "graph-homomorphism",
            "subgraph-isomorphism",
            "induced-subgraph-isomorphism",
        ):
            convention = data["relation_conventions"][kind]
            self.assertEqual(convention["pattern"], "G")
            self.assertEqual(convention["host"], "H")
            self.assertEqual(
                convention["exact_incoming_output"], "directed acyclic graphs"
            )
            self.assertIn(
                "not established", convention["undirected_only_exact_incoming"]
            )

    def test_saved_set_matching_verification_and_contiguous_prefix(self):
        evidence = json.loads(
            (ROOT / "results/family_sets_matching.json").read_text(encoding="utf-8")
        )
        self.assertTrue(evidence["successful"])
        self.assertGreaterEqual(evidence["tests_run"], 11)
        for name, digest in evidence["sha256"].items():
            self.assertEqual(
                hashlib.sha256((ROOT / name).read_bytes()).hexdigest(), digest, name
            )
        from np.registry import catalog, registry

        data = registry()
        k = data["frontier"]["implemented_k"]
        self.assertGreaterEqual(k, 47)
        self.assertTrue(
            {r["id"] for r in catalog()[:k]}
            <= set(data["frontier"]["implemented_problem_ids"])
        )

    def test_saved_deletion_verification_matches_algorithm_sources(self):
        evidence = json.loads(
            (ROOT / "results/family_deletions.json").read_text(encoding="utf-8")
        )
        self.assertTrue(evidence["successful"])
        self.assertGreaterEqual(evidence["tests_run"], 19)
        for name, digest in evidence["sha256"].items():
            self.assertEqual(
                hashlib.sha256((ROOT / name).read_bytes()).hexdigest(), digest, name
            )

    def test_partition_family_verification_matches_sources(self):
        evidence = json.loads(
            (ROOT / "results/family_partitions.json").read_text(encoding="utf8")
        )
        self.assertTrue(evidence["successful"])
        self.assertGreaterEqual(evidence["tests_run"], 15)
        for name, digest in evidence["sha256"].items():
            self.assertEqual(
                hashlib.sha256((ROOT / name).read_bytes()).hexdigest(), digest, name
            )

    def test_walk_family_verification_and_noncontiguous_selected_set(self):
        evidence = json.loads(
            (ROOT / "results/family_walks.json").read_text(encoding="utf8")
        )
        self.assertTrue(evidence["successful"])
        self.assertGreaterEqual(evidence["tests_run"], 11)
        for name, digest in evidence["sha256"].items():
            self.assertEqual(
                hashlib.sha256((ROOT / name).read_bytes()).hexdigest(), digest, name
            )
        from np.registry import registry, catalog

        data = registry()
        selected = set(data["frontier"]["implemented_problem_ids"])
        self.assertGreaterEqual(len(selected), 50)
        self.assertTrue(
            {"vertex-clique-partition", "longest-path", "longest-cycle"} <= selected
        )
        prefix = 0
        for row in catalog():
            if row["id"] not in selected:
                break
            prefix += 1
        self.assertEqual(data["frontier"]["implemented_k"], prefix)


if __name__ == "__main__":
    unittest.main()
