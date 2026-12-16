"""Fetch only the locked public inputs. Never unpack paths supplied by archives."""
import argparse
import hashlib
import json
import lzma
from pathlib import Path
import tarfile
import urllib.request

from .build import HERE, sha

DATA = HERE.parent / "data" / "downloads" / "competition"
MANIFEST = HERE / "public.json"
SATLIB = "https://www.cs.ubc.ca/~hoos/SATLIB/Benchmarks/SAT/"


def obtain(url, path, digest, fetch):
    if not path.exists() and fetch:
        path.parent.mkdir(parents=True, exist_ok=True)
        with urllib.request.urlopen(url, timeout=90) as stream:
            block = stream.read(24_000_001)
        if hashlib.sha256(block).hexdigest() != digest:
            raise ValueError(f"unrecognized download {url}")
        path.write_bytes(block)
    if not path.exists():
        raise FileNotFoundError(f"{path} missing. Run python -m np.native_sat.public --fetch")
    if sha(path) != digest:
        raise ValueError(f"wrong SHA256 for {path.name}")


def cases(suite, fetch=False):
    """Yield family, case name and original decompressed CNF bytes."""
    manifest = json.loads(MANIFEST.read_bytes())
    if suite in ("satlib", "all"):
        for item in manifest["satlib"]:
            path = DATA / Path(item["path"]).name
            obtain(SATLIB + item["path"], path, item["sha256"], fetch)
            family = "satlib/" + path.name.split(".")[0]
            names = set()
            with tarfile.open(path) as archive:
                for m in archive:
                    if not m.isfile():
                        continue
                    name = Path(m.name).name
                    if not name.endswith(".cnf") or name in names or m.size > 32_000_000:
                        raise ValueError("unexpected SATLIB member")
                    names.add(name)
                    yield family, name, archive.extractfile(m).read()
            if len(names) != item["count"]:
                raise ValueError("incomplete SATLIB suite")
    if suite in ("main2025", "all"):
        for item in manifest["main2025"]:
            path = DATA / (item["gbd"] + ".cnf.xz")
            obtain("https://benchmark-database.de/file/" + item["gbd"], path, item["sha256"], fetch)
            with lzma.open(path) as f:
                data = f.read(180_000_001)
            if len(data) > 180_000_000:
                raise ValueError("instance exceeds decompression budget")
            yield "main2025/" + item["family"], item["filename"].removesuffix(".xz"), data


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--suite", choices=["all", "satlib", "main2025"], default="all")
    cli.add_argument("--fetch", action="store_true")
    args = cli.parse_args()
    print(sum(1 for _ in cases(args.suite, args.fetch)), "public CNFs verified")
