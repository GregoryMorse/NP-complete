"""Compile a bounded source census; never promote catalog presence to a proof.

Raw publisher prose stays in ignored caches. Outputs contain names, identifiers,
provenance, and review status. Original rank v1 and the active square are unchanged.
"""

import csv
import hashlib
import json
import re
from collections import Counter
from pathlib import Path
from urllib.parse import urljoin

from bs4 import BeautifulSoup
from catalog_views import write_full_catalog

ROOT = Path(__file__).resolve().parents[1]
RAW = ROOT / "data" / "raw"
CK = "https://www.csc.kth.se/~viggo/wwwcompendium/"
LIV = "https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html"
GJ = "https://github.com/CodingThrust/problem-reductions/issues/183"


def spaced(name: str) -> str:
    return re.sub(r"(?<=[a-z])(?=[A-Z])", " ", " ".join(name.split()))


def key(name: str) -> str:
    # Name matching only; this does not establish semantic identity.
    return re.sub(r"[^a-z0-9]", "", name.lower())


def main() -> None:
    rows = []

    def add(identifier, name, collection, locator, url, family, status, notes=""):
        rows.append(dict(id=identifier, name=name, collection=collection, locator=locator,
                         source_url=url, family=family, evidence_status=status,
                         active_square="no", notes=notes))

    with (ROOT / "ranked_catalog.csv").open(encoding="utf-8", newline="") as stream:
        ranked = list(csv.DictReader(stream))
    active_k = json.loads((ROOT / "reductions.json").read_text(encoding="utf-8"))["frontier"]["implemented_k"]
    for row in ranked:
        add("rank-v1:" + row["id"], row["id"].replace("-", " "), "rank-v1",
            row["rank"], "PROBLEMS.md", "ranked core", row["status"], row["question"])
        if int(row["rank"]) <= active_k:
            rows[-1]["active_square"] = "yes"

    ck_files = sorted((RAW / "compendium").glob("*.html"),
                      key=lambda p: int(re.search(r"\d+", p.stem)[0]))
    for path in ck_files:
        soup = BeautifulSoup(path.read_bytes(), "html.parser")
        name = " ".join(soup.title.get_text(" ", strip=True).split())
        up = soup.find("link", rel="up")
        category = ""
        if up:
            category = next((a.get_text(" ", strip=True) for a in soup.find_all("a", href=up["href"])
                             if a.get_text(" ", strip=True)), "")
        text = soup.get_text(" ", strip=True)
        gj = re.search(r"Garey and Johnson:\s*([A-Z]+\d+(?:\s*,\s*[A-Z]+\d+)*)", text)
        note = "Historical optimization entry; threshold projection and exact variant require audit."
        if gj:
            note += " Source cross-reference: " + gj.group(1) + "."
        add("ck:" + path.stem, name, "Crescenzi-Kann", path.name, CK + path.name,
            category, "primary_catalog_entry_inspected", note)
    if len(ck_files) != 229:
        raise ValueError("expected the complete 229-page fixed compendium census")

    soup = BeautifulSoup((RAW / "liverpool_annotated.html").read_bytes(), "html.parser")
    text = " ".join(soup.get_text(" ", strip=True).split())
    matches = list(re.finditer(r"Number:\s*(\d+)\s*Name:\s*(.*?)\s*Input:", text))
    for match in matches:
        number = int(match.group(1))
        if number == 0:
            continue  # Illustrative Wombat Eating Assignment is NOT an NP-hard entry.
        label = re.sub(r"\s+\d+(?:-\d+)?\s*$", "", match.group(2)).strip()
        add(f"liv:{number:03}", label, "Liverpool annotated list", f"Number {number}", LIV,
            "selected decision problems", "primary_teaching_catalog_entry_inspected",
            "Historical source status; theorem/variant audit pending. Introductory example 0 excluded.")
    if sum(r["collection"] == "Liverpool annotated list" for r in rows) != 88:
        raise ValueError("expected Liverpool entries 1..88")

    soup = BeautifulSoup((RAW / "csplib_index.html").read_bytes(), "html.parser")
    for tr in soup.find_all("tr"):
        cells = tr.find_all("td")
        if len(cells) < 2:
            continue
        anchor = cells[0].find("a", href=True)
        if not anchor or not re.fullmatch(r"prob\d+", anchor.get_text(strip=True)):
            continue
        identifier = anchor.get_text(strip=True)
        add("csplib:" + identifier, cells[1].get_text(" ", strip=True), "CSPLib",
            identifier, urljoin("https://www.csplib.org/Problems/", anchor["href"]),
            "constraint benchmark families", "primary_index_only",
            "Catalog task, not a claim of NP-completeness. Variable-size formulation and bounds need review.")

    issue = json.loads((RAW / "gj_extraction_issue_183.json").read_text(encoding="utf-8"))
    gj_rows = re.findall(r"^\|\s*(P\d+)\s*\|\s*([^|]+)\|\s*([^|]+)\|", issue["body"], re.M)
    if len(gj_rows) != 342:
        raise ValueError("expected the contributed extraction's 342 rows")
    for identifier, name, code in gj_rows:
        code = code.strip()
        note = "Secondary contributed extraction; original-book audit pending. NOT a complexity proof."
        if code.startswith("OPEN"):
            note += " Historical open-problem appendix: status may now be P, NP-complete, or still unresolved."
        if "(*)" in name:
            note += " Source flags stronger/uncertain complexity; exclude from NP square until membership is checked."
        add("gj-discovery:" + identifier, spaced(name.strip()), "GJ contributed extraction",
            code if code != "—" else identifier, GJ, "historical appendix discovery",
            "secondary_discovery_only", note)

    # Selected named variants from the NP and counting sections of the authors'
    # pinned 2026 draft. Page locators refer to printed draft pages, not the
    # separately published final edition. These are discovery entries.
    modern = [
        ("bounded-occurrence-3sat", "Bounded-occurrence 3-SAT", "1.2.4", 49),
        ("positive-3sat", "Positive 3-SAT (tractable control)", "1.2.5", 52),
        ("two-colorable-perfect-matching", "2-colorable perfect matching", "1.3.2", 61),
        ("cryptarithms", "Variable-base cryptarithms", "1.3.3", 62),
        ("push-blocks", "Pushing 1 by 1 blocks (specified puzzle variant)", "1.3.4", 65),
        ("mario-bounded", "Generalized Super Mario Bros. (specified variant)", "1.3.5", 69),
        ("phutball-one-move", "Phutball one-move win", "1.3.6", 71),
        ("planar-3sat", "Planar 3-SAT", "2.3", 81),
        ("linked-planar-3sat", "Linked planar 3-SAT", "2.4", 82),
        ("planar-cubic-vc", "Planar maximum-degree-3 vertex cover", "2.5.1", 85),
        ("planar-cubic-is", "Planar maximum-degree-3 independent set", "2.5.1", 85),
        ("planar-ds", "Planar dominating set", "2.5.2", 87),
        ("planar-dhc", "Planar directed Hamiltonian cycle", "2.5.3", 88),
        ("shakashaka", "Shakashaka", "2.6.1", 90),
        ("rectilinear-monotone-planar-3sat", "Planar rectilinear monotone 3-SAT", "2.6.2", 91),
        ("planar-1in3", "Planar 1-in-3-SAT", "2.6.3", 95),
        ("planar-x3c", "Planar X3C", "2.6.3", 95),
        ("planar-3dm", "Planar 3-dimensional matching", "2.6.3", 95),
        ("positive-planar-1in3", "Positive planar 1-in-3-SAT", "2.6.4", 100),
        ("fixed-angle-chain", "Flattening fixed-angle chains", "2.6.5", 101),
        ("planar-nae3", "Planar NAE-3-SAT (tractable boundary)", "2.7", 102),
        ("planar-circuit-sat", "Planar circuit SAT", "3.3", 110),
        ("light-up", "Light Up", "3.4.1", 111),
        ("cubic-planar-hc", "Maximum-degree-3 planar Hamiltonian cycle", "4.2.1", 121),
        ("grid-hc", "Grid graph Hamiltonian cycle", "4.2.2", 121),
        ("cubic-grid-hc", "Maximum-degree-3 grid graph Hamiltonian cycle", "4.2.3", 127),
        ("catan-longest-road", "Settlers of Catan longest road", "4.3.1", 130),
        ("slitherlink", "Slitherlink", "4.3.2", 130),
        ("lawn-mowing", "Lawn mowing and milling", "4.3.3", 132),
        ("one-planarity", "1-planarity", "5.4.2", 142),
        ("disk-packing", "Disk packing (representation audit required)", "5.4.4", 148),
        ("edge-matching", "Edge matching puzzle", "5.5.1", 150),
        ("signed-edge-matching", "Signed edge matching puzzle", "5.5.2", 152),
        ("jigsaw", "Generalized jigsaw", "5.5.3", 153),
        ("polyomino-tiling", "Polyomino tiling", "5.5.4", 153),
        ("clickomania", "Clickomania", "5.6.1", 156),
        ("tetris", "Offline Tetris (specified rule set)", "5.6.2", 158),
        ("grid-tiling", "Grid tiling", "7.13.1", 192),
        ("grid-tiling-le", "Grid tiling with inequalities", "7.13.2", 194),
        ("unit-disk-recognition", "Unit disk graph recognition (membership audit)", "7.13.3", 196),
        ("perfect-codes", "Graph perfect codes", "7.14.3", 199),
        ("fewest-clues", "Fewest clues (higher-class audit, outside default NP list)", "11.7", 279),
    ]
    for identifier, name, section, page in modern:
        add("dgh26:" + identifier, name, "Demaine-Gasarch-Hajiaghayi 2026 draft",
            f"section {section}, printed p. {page}",
            "https://hardness.mit.edu/drafts/2026-02-16.pdf", "modern named variants",
            "source_section_located_variant_audit_pending",
            "Do not infer NP membership merely from NP-hardness; game length and geometric coordinates matter.")

    # Reviewed supplements survive regeneration of the fixed historical census.
    base_count=len(rows)
    supplements_path=ROOT / "curated_inventory.json"
    supplements=json.loads(supplements_path.read_text(encoding="utf-8"))
    if base_count!=supplements["base_census_records"]:
        raise ValueError("fixed source census changed; review the declared baseline")
    for item in supplements["records"]:
        if item["id"] in {r["id"] for r in rows}:
            raise ValueError("duplicate curated source identifier: "+item["id"])
        add(item["id"],item["name"],item["collection"],item["locator"],item["source_url"],
            item["family"],item["evidence_status"],item["notes"])

    output = ROOT / "inventory.csv"
    with output.open("w", encoding="utf-8", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    groups = Counter(key(r["name"]) for r in rows)
    collections = Counter(r["collection"] for r in rows)
    manifest = json.loads((RAW / "manifest.json").read_text(encoding="utf-8"))
    summary = {
        "schema_version": 2, "snapshot": supplements["updated"], "base_census_snapshot": "2026-10-27",
        "source_records": len(rows), "base_source_records": base_count,
        "curated_additions": len(supplements["records"]),
        "curated_inventory_sha256": hashlib.sha256(supplements_path.read_bytes()).hexdigest(),
        "exact_normalized_name_groups": len(groups),
        "semantic_unique_problem_count": None,
        "counts_by_collection": dict(collections),
        "scope": "fixed catalog census plus selected named 2026 variants and reviewed curated additions",
        "rank_v1_unchanged": True, "active_k": active_k,
        "unavailable_sources": [r for r in manifest["records"] if r["status"] == "failed"],
        "source_hashes": {r["file"]: r["sha256"] for r in manifest["records"] if "sha256" in r},
        "inventory_sha256": hashlib.sha256(output.read_bytes()).hexdigest(),
        "warnings": ["Source records and name groups are NOT counts of distinct audited NP-complete languages.",
                     "Contributed GJ extraction includes historical open and higher-class problems.",
                     "Optimization thresholds, finite witness encodings, aliases and classification require audit."]
    }
    (ROOT / "inventory_summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    lines = ["# Established problem inventory", "",
             "Generated from the bounded census in [CENSUS.md](CENSUS.md). Names and locators only; source prose is not reproduced.", "",
             f"**{len(rows)} source records; {len(groups)} exact normalized name groups.** Neither number is a count of semantically distinct audited NP-complete problems. Rank v1 is stable; active k={active_k}.", "",
             "Machine-readable [CSV](inventory.csv) and [summary/provenance](inventory_summary.json).", ""]
    for collection in collections:
        lines += ["## " + collection, "", "| ID | Problem or family | Locator | Evidence status |", "|---|---|---|---|"]
        for row in rows:
            if row["collection"] == collection:
                label = row["name"].replace("|", "/")
                lines.append(f"| `{row['id']}` | [{label}]({row['source_url']}) | {row['locator']} | {row['evidence_status']} |")
        lines.append("")
    (ROOT / "NP_INVENTORY.md").write_text("\n".join(lines) + "\n", encoding="utf-8")
    # Keep the user's main Markdown catalog comprehensive too. Namespaces in
    # this appendix cannot be confused with numeric implementation ranks.
    appendix = ["<!-- BEGIN BROAD INVENTORY -->", "## Additional established source entries", "",
                f"The {len(ranked)} ranked entries above and these {len(rows)-len(ranked)} additional source records make up the {len(rows)}-record inventory. "
                f"Aliases and variant/classification audits remain explicit; these are not {len(rows)} distinct proved NP-complete languages. "
                "See [parameter profiles](PARAMETERS.md), [full provenance CSV](inventory.csv), and [census scope](CENSUS.md).", ""]
    for collection in collections:
        if collection == "rank-v1":
            continue
        appendix += ["### " + collection, "", "| ID | Problem or family | Locator | Evidence status |", "|---|---|---|---|"]
        for row in rows:
            if row["collection"] == collection:
                label = row["name"].replace("|", "/")
                appendix.append(f"| `{row['id']}` | [{label}]({row['source_url']}) | {row['locator']} | {row['evidence_status']} |")
        appendix.append("")
    appendix.append("<!-- END BROAD INVENTORY -->")
    main_catalog = ROOT / "PROBLEMS.md"
    core = main_catalog.read_text(encoding="utf-8").split("<!-- BEGIN BROAD INVENTORY -->")[0].rstrip()
    main_catalog.write_text(core + "\n\n" + "\n".join(appendix) + "\n", encoding="utf-8")
    write_full_catalog(ROOT)
    print(json.dumps({"records": len(rows), "name_groups": len(groups), "collections": dict(collections)}, indent=2))


if __name__ == "__main__":
    main()
