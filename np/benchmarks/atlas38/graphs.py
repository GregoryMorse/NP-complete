"""Identify the graph overlap with the five retired inputs after scoring."""
from hashlib import sha256
import json
from pathlib import Path

from np.benchmarks.atlas08.panel import cnf
from np.benchmarks.atlas36 import audit
from np.benchmarks.atlas36.run import INPUTS
from np.native_sat.build import sha

HERE = Path(__file__).resolve().parent


def compare_graphs():
    """Compare decoded graphs under their exact original vertex indices."""
    groups = {}
    for manifest in (INPUTS, HERE / "inputs.json"):
        for row in json.loads(manifest.read_bytes())["instances"]:
            if row["family"] != "independent-set":
                continue
            n, k = map(int, row["filename"].split(".")[0].split("-")[2::2])
            src = cnf(row["gbd"])
            audit.require(sha(src) == row["sha256"], "CNF drift")
            adj = audit.graph(audit.clauses(src, row), n, k)
            graph = tuple(tuple(sorted(adj[i])) for i in range(1, n+1))
            groups.setdefault(graph, []).append(row["gbd"])
    return {sha256(json.dumps(key, separators=(",", ":")).encode()).hexdigest(): sorted(ids)
            for key, ids in groups.items()}


if __name__ == "__main__":
    print(json.dumps(compare_graphs(), indent=2))
