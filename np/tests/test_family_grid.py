"""Selected family closure has positive and unsatisfiable end-to-end counts."""

import unittest
import json
import os
import time
from pathlib import Path
from np.registry import build_reduction
from np.routing import family_coverage, build_path, build_route
from np.testing.fixtures import boundary_examples
from np.lab import models, oracle_models
from np.verify import audit_witnesses


class FamilyGridTests(unittest.TestCase):
    def test_every_selected_family_cell_with_positive_and_negative_counts(self):
        started = time.perf_counter()
        records = []
        root = Path(__file__).resolve().parents[1]
        trace = os.environ.get("NP_TRACE_FAMILY_GRID") == "1"
        for exact in (False, True):
            coverage = family_coverage(exact=exact)
            self.assertEqual(coverage["covered_cells"], coverage["ordered_cells"])
            self.assertGreaterEqual(coverage["k"], 30)
            for positive in (False, True):
                fixtures = boundary_examples(positive)
                for cell in coverage["cells"]:
                    with self.subTest(
                        exact=exact,
                        positive=positive,
                        source=cell["source"],
                        target=cell["target"],
                    ):
                        p = fixtures[cell["source"]]
                        if trace:
                            (root / "tmp/family_current.json").write_text(
                                json.dumps(
                                    dict(
                                        exact=exact,
                                        positive=positive,
                                        source=cell["source"],
                                        target=cell["target"],
                                        phase="build",
                                    )
                                ),
                                encoding="utf-8",
                            )
                        begin = time.perf_counter()
                        if cell["status"] == "direct":
                            r = build_reduction(cell["direct_variants"][0], p)
                        elif cell["status"] == "identity":
                            r = build_path(cell["source"], [], p)
                        else:
                            r = build_route(cell["composed_fallbacks"][0], p)
                        if trace:
                            (root / "tmp/family_current.json").write_text(
                                json.dumps(
                                    dict(
                                        exact=exact,
                                        positive=positive,
                                        source=cell["source"],
                                        target=cell["target"],
                                        phase="audit",
                                        parameters=r.target.parameters,
                                    )
                                ),
                                encoding="utf-8",
                            )
                        result = audit_witnesses(r, oracle_models(p), models(r.target))
                        if positive:
                            self.assertGreater(result.source_count, 0)
                            if r.counting == "bijective":
                                self.assertEqual(
                                    result.source_count, result.target_count
                                )
                            else:
                                self.assertGreater(
                                    result.target_count, result.source_count
                                )
                        else:
                            self.assertEqual(
                                (result.source_count, result.target_count), (0, 0)
                            )
                        if exact:
                            self.assertEqual(r.counting, "bijective")
                        records.append(
                            dict(
                                exact=exact,
                                positive=positive,
                                source=cell["source"],
                                target=cell["target"],
                                counting=r.counting,
                                audit=result.to_dict(),
                                destination_parameters=r.target.parameters,
                                elapsed_seconds=time.perf_counter() - begin,
                            )
                        )
        report = dict(
            successful=len(records) == 4 * coverage["ordered_cells"],
            problem_count=coverage["k"],
            ordered_cells_per_view=coverage["ordered_cells"],
            total_audits=len(records),
            positive_audits=sum(r["positive"] for r in records),
            negative_audits=sum(not r["positive"] for r in records),
            elapsed_seconds=time.perf_counter() - started,
            scope="Two explicitly named finite boundary fixture families per pair, including actual positive witnesses; not unrestricted correctness or a competition benchmark.",
            records=records,
        )
        (root / "results/family_grid.json").write_text(
            json.dumps(report, indent=2) + "\n", encoding="utf-8"
        )
        self.assertTrue(
            report["successful"], "family grid has incomplete or failed cells"
        )


if __name__ == "__main__":
    unittest.main()
