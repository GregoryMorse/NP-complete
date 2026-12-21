"""Preserve signed pairs for offline recomputation of sweep overlaps."""
import gzip
import json
from pathlib import Path
import tempfile

from .compare import projection, sha, cases, base


def main():
    seen=json.loads(Path("observed.json").read_bytes())["records"]
    runs=json.loads(Path("checked.json").read_bytes())["records"]
    data={}
    for info in seen:
        i=info["index"]
        src=Path(f"events-{i}.json")
        if sha(src)!=info["sha"]:
            raise ValueError("observer drift")
        data[src.name]=src.read_text()
    for r in runs:
        i=r["index"]
        with tempfile.TemporaryDirectory(dir=".") as name:
            folder=Path(name)
            projection(base.cnf(cases[i]["gbd"]),folder,r["mode"])
            if sha(folder/"merges")!=r["merges"] or sha(folder/"prefix")!=r["prefix"]:
                raise ValueError("projection changed")
            data[f'{i}-{r["mode"]}']=(folder/"merges").read_text()
    blob=json.dumps(data,sort_keys=True,separators=(",",":")).encode()
    Path("links.json.gz").write_bytes(gzip.compress(blob,compresslevel=6,mtime=0))


if __name__=="__main__":
    main()
