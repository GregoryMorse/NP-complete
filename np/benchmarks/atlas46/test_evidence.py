"""Receipt integrity checks without the large proofs or downloaded benchmarks."""

import hashlib
import json
import unittest
from pathlib import Path

from np.benchmarks.atlas45.inputs import cases


def record(name):
    return json.loads(Path(__file__).with_name(name).read_bytes())


class Evidence(unittest.TestCase):
    def test_digests(self):
        evidence = record("receipts.json")
        pins = evidence["source_sha256"] | evidence["transfers_sha256"]
        for file, expected in pins.items():
            if file.endswith(".xz"):
                self.assertRegex(expected, r"^[0-9a-f]{64}$")
                continue
            self.assertEqual(
                hashlib.sha256(Path(__file__).with_name(file).read_bytes()).hexdigest(),
                expected,
                file,
            )

    def test_comparisons(self):
        for cone, width, i, last, out, direct in zip(
            record("cones.json"),
            (13, 16),
            (111, 1),
            (15, 27),
            ([-1230, -3090], [2925, 1379]),
            ([123, 123], [28, 248]),
            strict=True,
        ):
            with self.subTest(width=width):
                data = record(f"product{width}.json")
                self.assertEqual(data["index"], i)
                self.assertEqual(data["original"], cases[i]["sha256"])
                self.assertEqual(data["gbd"], cases[i]["gbd"])
                self.assertEqual(cone["gbd"], data["gbd"])
                self.assertEqual(cone["signedness_and_bit_matches"], [[0, 0, last]])
                self.assertEqual(cone["direct_products"], direct)
                self.assertEqual(
                    cone["primary_wires"] - cone["input_aliases"], 2 * width
                )
                self.assertEqual(set(out), set(cone["output_literals"]))
                self.assertEqual(data["columns"][-1]["output"], out)
                self.assertEqual(
                    [x["column"] for x in data["columns"]], list(range(last + 1))
                )
                self.assertEqual(len(data["columns"][-1]["bit_ids"]), 2)
                first_id = cases[i]["m"]
                last_id = first_id + data["steps"]
                for col in data["columns"]:
                    for step in col["bit_ids"]:
                        self.assertTrue(first_id < step < last_id)
                    first_id += col["steps"]
                tail = 1 if width == 13 else 3
                self.assertEqual(last_id - data["columns"][-1]["bit_ids"][-1], tail)
                checked = data["checked"]
                self.assertEqual(checked["deleted"], 0)
                self.assertEqual(
                    checked["pure"] + checked["rat"], data["stats"]["definition"]
                )
                self.assertEqual(
                    checked["rup"],
                    data["stats"]["derived"]
                    + data["stats"].get("gate", 0)
                    + data["stats"].get("original", 0),
                )
                self.assertEqual(
                    checked["rup"] + checked["rat"] + checked["pure"], data["steps"]
                )
                self.assertRegex(data["proof"], r"^[0-9a-f]{64}$")
                self.assertTrue(
                    all(
                        data[k] > 0
                        for k in ("bytes", "seconds", "lrat_seconds", "strict_seconds")
                    )
                )
