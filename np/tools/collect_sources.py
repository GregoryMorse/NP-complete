"""Download a fixed source census into an ignored research cache.

Read-only HTTPS requests; writes only inside np/data/raw. No recursive crawling.
The editors' problem pages are a fixed same-directory, deduplicated index list.
"""

import hashlib
import json
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from urllib.parse import urldefrag, urljoin, urlparse

import requests
from bs4 import BeautifulSoup

ROOT = Path(__file__).resolve().parents[1]
CACHE = ROOT / "data" / "raw"
INDEX_URL = "https://www.csc.kth.se/~viggo/wwwcompendium/node276.html"
SOURCES = {
    "compendium_home.html": "https://www.csc.kth.se/tcs/compendium/",
    "compendium_index.html": INDEX_URL,
    "garey_johnson_appendix.pdf": "https://perso.limos.fr/~palafour/PAPERS/PDF/Garey-Johnson79.pdf",
    "handbook_2021.html": "https://ebooks.iospress.nl/ISBN/978-1-64368-161-0/",
    "liverpool_annotated.html": "https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html",
    "modern_hardness_2026.pdf": "https://hardness.mit.edu/drafts/2026-02-16.pdf",
    "garey_johnson_http.pdf": "http://perso.limos.fr/~palafour/PAPERS/PDF/Garey-Johnson79.pdf",
    "gj_extraction_issue_183.json": "https://api.github.com/repos/CodingThrust/problem-reductions/issues/183",
    "csplib_index.html": "https://www.csplib.org/Problems/",
}


def fetch(item: tuple[str, str]) -> dict:
    name, url = item
    destination = CACHE / name
    try:
        if destination.exists():
            content = destination.read_bytes()
            status = "cached"
        else:
            response = requests.get(url, timeout=(15, 45),
                                    headers={"User-Agent": "NP research bibliography collector/1.0"})
            response.raise_for_status()
            content = response.content
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(content)
            status = "downloaded"
        return {"file": name, "url": url, "status": status, "bytes": len(content),
                "sha256": hashlib.sha256(content).hexdigest()}
    except requests.RequestException as error:
        return {"file": name, "url": url, "status": "failed", "error": str(error)}


def main() -> None:
    CACHE.mkdir(parents=True, exist_ok=True)
    records = []
    for item in SOURCES.items():
        record = fetch(item)
        records.append(record)
        print(record["file"], record["status"], flush=True)
    index = CACHE / "compendium_index.html"
    if index.exists():
        soup = BeautifulSoup(index.read_bytes(), "html.parser")
        urls = set()
        for anchor in soup.find_all("a", href=True):
            label = anchor.get_text(" ", strip=True)
            url = urldefrag(urljoin(INDEX_URL, anchor["href"]))[0]
            # Only uppercase problem links from this fixed index. Exclude
            # images, navigation, arbitrary domains, and recursive links.
            if label and label == label.upper() and any(ch.isalpha() for ch in label):
                parsed = urlparse(url)
                if parsed.netloc == "www.csc.kth.se" and parsed.path.startswith("/~viggo/wwwcompendium/node"):
                    urls.add(url)
        if len(urls) > 300:
            raise ValueError("unexpected index growth: inspect before fetching")
        jobs = [("compendium/" + url.rsplit("/", 1)[-1], url) for url in sorted(urls)]
        print(f"Fixed compendium census: {len(jobs)} unique problem pages", flush=True)
        with ThreadPoolExecutor(max_workers=2) as pool:
            for i, record in enumerate(pool.map(fetch, jobs), 1):
                records.append(record)
                if i % 25 == 0 or record["status"] == "failed":
                    print(i, "of", len(jobs), record["status"], flush=True)
    manifest = {"snapshot": "2026-10-27", "scope": "fixed named sources and compendium index", "records": records}
    (CACHE / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    print("Completed:", sum(r["status"] != "failed" for r in records), "of", len(records), flush=True)


if __name__ == "__main__":
    main()
