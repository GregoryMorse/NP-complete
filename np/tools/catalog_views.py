"""One full catalog, with a separately named stable implementation queue."""

import csv
import json


def write_full_catalog(root):
    with (root / "ranked_catalog.csv").open(encoding="utf-8",newline="") as stream:
        ranked = list(csv.DictReader(stream))
    with (root / "inventory.csv").open(encoding="utf-8",newline="") as stream:
        inventory = list(csv.DictReader(stream))
    by_record = {row["id"]:row for row in inventory}
    profiles = {}
    if (root / "parameters.json").exists():
        profiles = {r["id"]:r for r in json.loads((root / "parameters.json").read_text(encoding="utf-8"))["ranked"]}
    active = json.loads((root / "reductions.json").read_text(encoding="utf-8"))["frontier"]["implemented_k"]
    result = []
    for row in ranked:
        record_id = "rank-v1:"+row["id"]
        source = by_record[record_id]
        profile = profiles.get(row["id"],{})
        result.append({"rank":row["rank"],"id":row["id"],"record_id":record_id,
                       "name":source["name"],"question":row["question"],"evidence":row["evidence"],
                       "status":row["status"],"collection":source["collection"],"locator":source["locator"],
                       "source_url":source["source_url"],"family":source["family"],
                       "active_square":"yes" if int(row["rank"]) <= active else "no",
                       "parameter_profile":profile.get("profile","pending"),
                       "schema_status":profile.get("schema_status","pending")})
    for source in inventory:
        if source["collection"] == "rank-v1":
            continue
        result.append({"rank":"","id":source["id"],"record_id":source["id"],"name":source["name"],
                       "question":"","evidence":source["notes"],"status":source["evidence_status"],
                       "collection":source["collection"],"locator":source["locator"],
                       "source_url":source["source_url"],"family":source["family"],"active_square":"no",
                       "parameter_profile":"variant_audit_pending","schema_status":"source_record_only"})
    if len(result) != len(inventory) or len({r["id"] for r in result}) != len(result):
        raise ValueError("full catalog must preserve every uniquely identified source record")
    with (root / "catalog.csv").open("w",encoding="utf-8",newline="") as stream:
        writer = csv.DictWriter(stream,fieldnames=list(result[0]))
        writer.writeheader()
        writer.writerows(result)
    return len(result)
