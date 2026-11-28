"""Reusable case counts and mandatory positive/multiplicity evidence."""

import unittest
import json
from pathlib import Path
from np.lab import count, models, oracle_models
from np.testing.fixtures import (
    cases,
    encode_instance,
    decode_instance,
    boundary_examples,
)
from np.testing.counting import audit_registered_examples


class FixtureLibraryTests(unittest.TestCase):
    def test_portable_cases_against_independent_oracles_and_native_counts(self):
        for case in cases().values():
            with self.subTest(case=case.id):
                self.assertEqual(
                    decode_instance(encode_instance(case.instance)), case.instance
                )
                expected = set(oracle_models(case.instance))
                actual = list(models(case.instance))
                self.assertEqual(len(actual), len(set(actual)))
                self.assertEqual(set(actual), expected)
                self.assertEqual(len(expected), case.expected_count)
                self.assertEqual(count(case.instance), case.expected_count)

    def test_positive_and_negative_boundary_roles_are_not_vacuous(self):
        from np.registry import registry

        expected = {
            r[key]
            for r in registry()["implementations"]
            for key in ("source", "target")
        }
        self.assertTrue(expected <= set(boundary_examples(True)))
        self.assertTrue(expected <= set(boundary_examples(False)))
        for problem, instance in boundary_examples(True).items():
            with self.subTest(problem=problem):
                self.assertGreater(count(instance), 0)
        for problem, instance in boundary_examples(False).items():
            with self.subTest(problem=problem):
                self.assertEqual(count(instance), 0)

    def test_every_primitive_has_positive_and_separate_strict_count_evidence(self):
        report = audit_registered_examples()
        self.assertEqual(report["primitive_variants"], report["positive_cases"])
        self.assertGreaterEqual(report["strict_count_increase_cases"], 17)

    def test_portable_invalid_encodings_are_rejected(self):
        from np.testing.fixtures import decode_instance

        path = Path(__file__).resolve().parents[1] / "invalid_fixtures.json"
        data = json.loads(path.read_text(encoding="utf-8"))
        self.assertGreaterEqual(len(data["cases"]), 13)
        for case in data["cases"]:
            with self.subTest(case=case["id"]):
                self.assertEqual(case["expected_error"], "ValueError")
                with self.assertRaises(ValueError):
                    decode_instance(case["instance"])


if __name__ == "__main__":
    unittest.main()
