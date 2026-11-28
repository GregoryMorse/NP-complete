"""Replay exact counts and sizes for the input-dependent root masks."""
import hashlib
import json
from pathlib import Path

from np.graphs import Graph, brute_cycles
from np.optimality.memory import limit_memory, peak_memory
from np.research.path_masks import reduce_path
from np.rubin import HamiltonianPath, brute_paths, path_to_cycle
from np.tests.test_hamiltonian import all_graphs
from np.verify import audit_witnesses


def main():
    memory = limit_memory(100)
    stats = {}
    for directed, max_vertices in ((True, 4), (False, 5)):
        profiles = reduced_profiles = positive_reduced = 0
        for n in range(max_vertices + 1):
            for graph in all_graphs(n, directed):
                source = HamiltonianPath(graph)
                old = path_to_cycle(source)
                new = reduce_path(source)
                paths = tuple(brute_paths(source))
                audit_witnesses(new, paths, brute_cycles(new.target))
                assert new.target.nvertices == old.target.nvertices
                assert len(new.target.edges) <= len(old.target.edges)
                assert set(new.target.edges) <= set(old.target.edges)
                profiles += 1
                saved = len(new.target.edges) < len(old.target.edges)
                reduced_profiles += saved
                positive_reduced += saved and bool(paths)
        assert 0 < positive_reduced <= reduced_profiles
        stats["directed" if directed else "undirected"] = dict(
            profiles=profiles, smaller_output=reduced_profiles, positive_smaller_output=positive_reduced)
    for n, directed, expected in ((4, True, (5, 11, 5)), (5, False, (6, 9, 6))):
        source = HamiltonianPath(Graph(n, tuple(zip(range(n - 1), range(1, n))), directed))
        old, new = path_to_cycle(source), reduce_path(source)
        assert (new.target.nvertices, len(old.target.edges), len(new.target.edges)) == expected
        assert len(tuple(brute_paths(source))) == len(tuple(brute_cycles(new.target))) == 1
    folder = Path(__file__).resolve().parent
    result = dict(successful=True, canonical_admission=False, production_admission=False,
                  stats=stats, memory=memory, peak_job_commit_bytes=peak_memory(),
                  sha256={name: hashlib.sha256((folder / name).read_bytes()).hexdigest()
                          for name in ("path_masks.py", "verify_path_masks.py", "path_masks.md")})
    (folder / "path_masks_verification.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(stats)


if __name__ == "__main__":
    main()
