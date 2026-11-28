import csv
import hashlib
import json
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def rows(name):
    with (ROOT / name).open(encoding="utf-8", newline="") as stream:
        return list(csv.DictReader(stream))


class CensusIntegrityTests(unittest.TestCase):
    def test_source_census_is_complete_within_its_declared_indexes(self):
        inventory = rows("inventory.csv")
        curated=json.loads((ROOT/"curated_inventory.json").read_text(encoding="utf-8"))
        expected=curated["base_census_records"]+len(curated["records"])
        self.assertEqual(len(inventory), expected)
        self.assertEqual(len({r["id"] for r in inventory}), expected)
        self.assertEqual(sum(r["collection"] == "Crescenzi-Kann" for r in inventory), 229)
        self.assertEqual(sum(r["collection"] == "Liverpool annotated list" for r in inventory), 88)
        self.assertEqual(sum(r["collection"] == "CSPLib" for r in inventory), 98)
        self.assertFalse(any(r["id"] == "liv:000" for r in inventory))
        from np.registry import registry
        self.assertEqual(sum(r["active_square"] == "yes" for r in inventory),registry()["frontier"]["implemented_k"])
        secondary = [r for r in inventory if r["collection"] == "GJ contributed extraction"]
        self.assertEqual(len(secondary), 342)
        self.assertTrue(all(r["evidence_status"] == "secondary_discovery_only" for r in secondary))
        summary = json.loads((ROOT / "inventory_summary.json").read_text(encoding="utf-8"))
        self.assertIsNone(summary["semantic_unique_problem_count"])
        self.assertEqual(summary["source_records"],expected)
        self.assertEqual(summary["curated_inventory_sha256"],hashlib.sha256((ROOT/"curated_inventory.json").read_bytes()).hexdigest())
        addition=next(r for r in inventory if r["id"]=="standard:unary-bounded-ntm-acceptance")
        self.assertEqual(addition["active_square"],"no")
        self.assertEqual(addition["family"],"bounded-processes")
        self.assertIn("self-padded",addition["notes"])
        self.assertFalse(curated["records"][0]["related_variants"][0]["count_as_separate_inventory_record"])
        self.assertEqual(summary["inventory_sha256"], hashlib.sha256((ROOT / "inventory.csv").read_bytes()).hexdigest())

    def test_counting_and_technique_classification_boundaries(self):
        counting = rows("counting_catalog.csv")
        self.assertEqual(len(counting), 144)
        self.assertEqual(sum(r["evidence_kind"] == "A" for r in counting), 8)
        self.assertEqual(sum(r["evidence_kind"] == "F" for r in counting), 8)
        techniques = json.loads((ROOT / "sat_techniques.json").read_text(encoding="utf-8"))["techniques"]
        self.assertEqual(len(techniques), 91)
        autarky_clause = next(r for r in techniques if r["name"] == "Look-ahead autarky resolvents")
        self.assertEqual(autarky_clause["counting_effect"], "D")
        self.assertTrue(all(r["implementation_status"] == "inventory_not_implemented" for r in techniques))

    def test_parameter_profiles_and_main_catalog_include_the_full_census(self):
        data = json.loads((ROOT / "parameters.json").read_text(encoding="utf-8"))
        self.assertEqual(len(data["ranked"]), 100)
        self.assertEqual({r["id"] for r in data["ranked"]}, {r["id"] for r in rows("ranked_catalog.csv")})
        self.assertTrue(all(r["profile"] in data["profiles"] and r["required_parameters"] for r in data["ranked"]))
        main = (ROOT / "PROBLEMS.md").read_text(encoding="utf-8")
        self.assertTrue(all(f"`{r['id']}`" in main for r in rows("inventory.csv") if r["collection"] != "rank-v1"))

    def test_full_catalog_preserves_all_source_records_and_separate_queue(self):
        full = rows("catalog.csv")
        queue = rows("ranked_catalog.csv")
        inventory = rows("inventory.csv")
        self.assertEqual(len(full),len(inventory))
        self.assertEqual(len(queue),100)
        self.assertEqual({r["record_id"] for r in full},{r["id"] for r in inventory})
        self.assertEqual([r["id"] for r in full if r["rank"]],[r["id"] for r in queue])
        self.assertTrue(all(r["source_url"] and r["collection"] for r in full))

    def test_transfer_ledger_covers_inventory_without_unearned_completion_claims(self):
        data=json.loads((ROOT/"transfer_ledger.json").read_text(encoding="utf-8"))
        techniques=json.loads((ROOT/"sat_techniques.json").read_text(encoding="utf-8"))["techniques"]
        rows=data["sat_inventory_directional_audits"]
        self.assertEqual({r["id"] for r in rows},{r["id"] for r in techniques})
        self.assertEqual(len(data["mechanisms"]),31)
        self.assertEqual(len({r['id'] for r in data['mechanisms']}),31)
        self.assertTrue({'GT10','GT11','GT12','GT13','GT14','GT15','GT16','GT17'} <= {r['id'] for r in data['mechanisms']})
        self.assertEqual({rank for r in data['domain_expansions'] for rank in r['ranks']},set(range(11,48))|{49,51,52})
        self.assertTrue(all(r[d]=="technique_specific_audit_pending" for r in rows
                            for d in ("sat_to_hamiltonian","hamiltonian_to_sat")))
        self.assertEqual(data["sat_inventory_sha256"],hashlib.sha256((ROOT/"sat_techniques.json").read_bytes()).hexdigest())


if __name__ == "__main__":
    unittest.main()
