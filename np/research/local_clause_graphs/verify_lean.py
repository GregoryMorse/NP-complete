"""Audit the S01 mirror and local clause-graph minima with pinned Lean."""

import hashlib
import json
import os
import re
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from np.classic import threecnf_to_independent_set
from np.optimality.memory import limit_memory, peak_memory
from np.research.local_clause_graphs.check_prefix_rows import cases


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FORMAL = ROOT / "formal"
LEAN = FORMAL / "NPFormal/GraphSubset"
MODULES = (
    "BlockTransversals", "CliqueTransversals", "LocalTupleClauses", "LocalTupleRowCounts",
    "LocalTupleGraph", "SatIndependentSet", "OrCubeBounds", "OrCubeAttainment",
)
CLAIMS = (
    "BlockTransversals.codec", "BlockTransversals.exact_card", "CliqueTransversals.independentWitnesses",
    "LocalTupleClauses.satisfied", "LocalTupleClauses.shape", "LocalTupleGraph.liveWitnesses",
    "LocalTupleGraph.block_edges", "SatIndependentSet.reduction", "SatIndependentSet.count_eq",
    "SatIndependentSet.emitted", "SatIndependentSet.expected_closed",
    "OrCubeBounds.decision_lower", "OrCubeBounds.uniform_lower", "OrCubeBounds.decision_support",
    "OrCubeBounds.prefix_uniform", "OrCubeBounds.decision_size_optimum", "OrCubeBounds.uniform_size_optimum",
)
AXIOMS = re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
ESCAPES = re.compile(r"\b(sorry|admit|native_decide|sorryAx)\b|^\s*(axiom|unsafe|partial)\b|\bdecide\s+\+native", re.M)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def bits(n, mask):
    return tuple(bool(mask & (1 << i)) for i in range(n))


def code(word):
    return sum(bit << i for i, bit in enumerate(word))


def expected(source):
    reduction = threecnf_to_independent_set(source)
    target = reduction.target
    fields = target.parameters
    width = fields["n_v"]
    forward = []
    for u in range(1 << source.nvars):
        word = bits(source.nvars, u)
        if source.accepts(word):
            image = reduction.encode(word)
            forward.append([u, code(image), code(reduction.decode(image))])
    reverse = []
    target_worlds = 1 << width if width <= 10 else 0
    for v in range(target_worlds):
        word = bits(width, v)
        if target.accepts(word):
            preimage = reduction.decode(word)
            reverse.append([v, code(preimage), code(reduction.encode(preimage))])
    return dict(vertices=width, edges=[list(e) for e in target.graph.edges], edge_count=fields["m_e"],
                threshold=fields["k"], threshold_bits=fields["b_k"], vertex_id_bits=fields["vertex_id_bits"],
                witness_bits=fields["witness_bits"], at_most=False, forward=forward, reverse=reverse,
                target_worlds=target_worlds)


def replay(run, build, probe):
    sources = list(cases())
    data = build / "fixtures.json"
    raw = [[p.nvars, [[[abs(lit) - 1, lit > 0] for lit in row] for row in p.clauses]] for p in sources]
    data.write_text(json.dumps(raw), encoding="utf-8")
    actual = [json.loads(line) for line in run("--run", probe, data, timeout=600).splitlines()]
    for source, got in zip(sources, actual, strict=True):
        result = expected(source)
        if got != result or (result["target_worlds"] and len(result["forward"]) != len(result["reverse"])):
            raise AssertionError((source, got, result))
    return dict(profiles=len(actual), target_worlds=sum(a["target_worlds"] for a in actual),
                forward=sum(len(a["forward"]) for a in actual), reverse=sum(len(a["reverse"]) for a in actual))


def main():
    memory = limit_memory(1150)
    canonical = FORMAL / "verification.json"
    upstream = json.loads(canonical.read_text(encoding="utf-8"))
    if not upstream["successful"] or any(digest(ROOT / file) != h for file, h in upstream["sha256"].items()):
        raise AssertionError("Current successful canonical dependencies are required")
    pin = (FORMAL / "lean-toolchain").read_text().strip().replace("/", "--").replace(":", "---")
    bin_name = "lean.exe" if os.name == "nt" else "lean"
    lean_home = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    binary = lean_home / "toolchains" / pin / "bin" / bin_name
    probe = FORMAL / "LocalTupleGraphFixtures.lean"
    files = [LEAN / f"{m}.lean" for m in MODULES] + [probe]
    for path in files:
        if ESCAPES.search(path.read_text(encoding="utf-8")):
            raise AssertionError(f"Unexpected proof escape in {path.name}")
    with TemporaryDirectory(prefix="clause-graph-audit-", dir=ROOT / "tmp") as directory:
        build = Path(directory)
        env = dict(os.environ, LEAN_PATH=str(FORMAL / ".lake/build/lib/lean"))

        def run(*args, timeout=90):
            proc = subprocess.run([str(binary), "-j", "1", *map(str, args)], env=env, encoding="utf-8",
                                  capture_output=True, timeout=timeout)
            if proc.returncode:
                raise RuntimeError(proc.stdout + proc.stderr)
            return proc.stdout

        audit = build / "Audit.lean"
        imports = [f"import NPFormal.GraphSubset.{m}" for m in MODULES]
        commands = [f"#print axioms NPFormal.{name}" for name in CLAIMS]
        audit.write_text("\n".join(imports + commands) + "\n", encoding="utf-8")
        axioms = {name: [item.strip() for item in used.split(",") if item.strip()]
                  for name, used in AXIOMS.findall(run(audit))}
        if set(axioms) != {f"NPFormal.{name}" for name in CLAIMS}:
            raise AssertionError("Incomplete theorem audit")
        if any(set(used) - {"propext", "Classical.choice", "Quot.sound"} for used in axioms.values()):
            raise AssertionError("Unexpected axiom in clause-graph proof")
        checked = replay(run, build, probe)

    files += [canonical, HERE / "check_prefix_rows.py", Path(__file__), ROOT / "encodings/local_tuples.py",
              ROOT / "classic.py", ROOT / "graphs.py", ROOT / "model.py"]
    report = dict(successful=True, canonical_admission=True, axioms=axioms, replay=checked, memory=memory,
                  peak_job_commit_bytes=peak_memory(), sha256={p.relative_to(ROOT).as_posix(): digest(p) for p in files})
    receipt = HERE / "lean_verification.json"
    receipt.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"{len(axioms)} audited declarations. Replay {checked}. Peak {report['peak_job_commit_bytes']} bytes.")


if __name__ == "__main__":
    main()
