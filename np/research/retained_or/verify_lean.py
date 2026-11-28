"""Audit the retained OR bounds and replay the width-three emitter."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from np.optimality.memory import limit_memory, peak_memory
from np.model import CNF
from np.research.retained_or.compiler import grid_reduce
from np.research.retained_or.grid import build, dimensions
from np.research.retained_or.verify import host_cases


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FORMAL = ROOT / "np" / "formal"
MODULES = ("MinimalCNFSize", "RetainedORSize", "ShortResiduals", "HelperCapacity",
           "RetainedOR", "WideCapacity", "AxisSemantics", "AxisRows", "AxisModels",
           "GridRows", "GridWitnesses", "ForwardBlocks", "GridLocal", "GridFormula", "GridCompiler")


def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def replay_grid(lean, env):
    arities = (*range(3, 21), 31, 32, 33, 63, 64, 65, 127, 128, 129, 255, 256, 257, 1024, 4096)
    shapes = [(k, *(length - 2 for length in dimensions(k, 3))) for k in arities]
    specs = [f"{k},{r},{s}" for k, r, s in shapes]
    result = subprocess.run([str(lean), "-j", "1", "--run", str(HERE / "formal/GridReplay.lean"), *specs],
                            env=env, timeout=120, check=True, capture_output=True, text=True, encoding="utf-8")
    actual = [json.loads(line) for line in result.stdout.splitlines()]
    assert len(actual) == len(shapes)
    clauses, occurrences, inverses = 0, 0, 0
    for (k, r, s), observed in zip(shapes, actual):
        decision = build(k, "decision")
        exact = build(k, "exact")
        strict = build(k, "strict")
        n = k + 2*r + 2*s + 4
        assert decision.cnf.nvars == exact.cnf.nvars == n
        assert strict.cnf.nvars == n + 1 and strict.cnf.clauses == exact.cnf.clauses
        decision_rows = [list(row) for row in decision.cnf.clauses]
        exact_rows = [list(row) for row in exact.cnf.clauses]
        samples = []
        for port in (0, k // 2, k - 1):
            boundary = tuple(j in (port, k - 1) for j in range(k))
            canonical = exact.extend(boundary, port)
            samples.append([port, list(decision.extend(boundary, port)), port, list(canonical)])
            assert strict.extend(boundary, port, tag=True) == canonical + (True,)
        assert observed == [k, r, s, n, decision_rows, exact_rows, samples], k
        clauses += len(decision_rows) + len(exact_rows)
        occurrences += sum(map(len, decision_rows)) + sum(map(len, exact_rows))
        inverses += len(samples)
    return dict(layouts=len(shapes), maximum_arity=max(arities), clauses=clauses,
                literal_occurrences=occurrences, inverse_profiles=inverses)


def replay_compiler(lean, env, cache):
    cases = host_cases() + [CNF(3, ((1, -2) * 15 + (3,), (2, -2, 3, -3, 1), (-3,))),
                            CNF(2, ((1,) * 63, (-1, 2) * 17))]
    fixture = cache / "grid-hosts.json"
    fixture.write_text(json.dumps([[p.nvars, p.clauses] for p in cases]), encoding="utf-8")
    result = subprocess.run([str(lean), "-j", "1", "--run", str(HERE / "formal/FormulaReplay.lean"), str(fixture)],
                            env=env, timeout=120, capture_output=True, text=True, encoding="utf-8")
    assert result.returncode == 0, result.stdout + result.stderr
    actual = [json.loads(line) for line in result.stdout.splitlines()]
    assert len(actual) == len(cases)
    clauses, valuations, inverse_profiles = 0, 0, 0
    for source, observed in zip(cases, actual):
        decision, exact, strict = (grid_reduce(source, mode) for mode in ("decision", "exact", "strict"))
        payloads = [[r.target.nvars, [list(c) for c in r.target.clauses]] for r in (decision, exact, strict)]
        expected = []
        for mask in range(1 << source.nvars):
            word = tuple(bool(mask & (1 << i)) for i in range(source.nvars))
            valuations += 1
            if source.accepts(word):
                d = decision.lift(word)
                e = exact.lift(word)
                lo = strict.lift(word)
                hi = strict.lift(word, tag=True)
                expected.append([list(word), list(d), list(e), list(exact.decode(e)), list(lo), list(hi), 0, 1,
                                 list(strict.decode(lo)), list(strict.decode(hi))])
                inverse_profiles += 1
        assert observed == [*payloads, expected], source
        clauses += sum(r.target.size.clauses for r in (decision, exact, strict))
    return dict(sources=len(cases), clauses=clauses, source_valuations=valuations, inverse_profiles=inverse_profiles)


def main():
    memory = limit_memory(1100)
    baseline = FORMAL / "verification.json"
    parent = json.loads(baseline.read_text(encoding="utf-8"))
    assert parent["successful"]
    assert all(digest(FORMAL.parent / p) == h for p, h in parent["sha256"].items())
    pin = (FORMAL / "lean-toolchain").read_text(encoding="utf-8").strip()
    toolchain = pin.replace("/", "--").replace(":", "---")
    binary = ("lean.exe" if os.name == "nt" else "lean")
    lean = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan")) / "toolchains" / toolchain / "bin" / binary
    source_dir = HERE / "formal"
    inputs = [source_dir / f"{module}.lean" for module in MODULES]
    declarations = []
    for path in inputs:
        code = path.read_text(encoding="utf-8")
        assert not re.search(r"\b(sorry|admit|sorryAx|native_decide)\b|^\s*(axiom|unsafe|partial)\b|\bdecide\s+\+native",
                             code, re.M), path.name
        namespace = re.search(r"^namespace (\S+)", code, re.M)[1]
        declarations.extend(f"{namespace}.{name}" for name in
                            re.findall(r"^(?:abbrev|def|theorem) (\w+)", code, re.M))
    temporary_root = (ROOT / "np" / "tmp").resolve()
    with tempfile.TemporaryDirectory(prefix="or-proof-audit-", dir=temporary_root) as directory:
        cache = Path(directory).resolve()
        assert cache.parent == temporary_root
        env = dict(os.environ, LEAN_PATH=os.pathsep.join((str(cache), str(FORMAL / ".lake/build/lib/lean"))))
        for source in inputs:
            subprocess.run([str(lean), "-j", "1", "--root=" + str(source_dir), "-o",
                            str(cache / source.with_suffix(".olean").name), str(source)],
                           env=env, timeout=120, check=True)
        source = "".join(f"import {module}\n" for module in MODULES)
        source += "".join(f"#print axioms {name}\n" for name in declarations)
        run = subprocess.run([str(lean), "-j", "1", "--stdin"], env=env, input=source,
                             text=True, encoding="utf-8", capture_output=True, timeout=120, check=True)
        replay = replay_grid(lean, env)
        compiler = replay_compiler(lean, env, cache)
    audited = {name: dependencies.split(", ") if dependencies else []
               for name, dependencies in re.findall(
                   r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", run.stdout)}
    assert len(declarations) == len(set(declarations)) and set(audited) == set(declarations)
    assert all(set(axioms) <= {"propext", "Classical.choice", "Quot.sound"} for axioms in audited.values())
    report = dict(
        successful=True, canonical_admission=False, memory=memory, peak_job_commit_bytes=peak_memory(),
        scope="Arbitrary width-three CNFs with retained ports, exact decision M/L and helper lower "
              "bounds, all-width core and helper capacity, and pointwise decision, exact and factor-two "
              "witness correspondences for isolated and conjunctive width-three grid emission.",
        width_three_cross_language=replay,
        compiler_cross_language=compiler,
        audited_declarations=audited,
        sha256={str(p.relative_to(ROOT)).replace("\\", "/"): digest(p)
                for p in [baseline, Path(__file__).resolve(), HERE / "grid.py", HERE / "compiler.py", HERE / "verify.py",
                          HERE / "formal/GridReplay.lean", HERE / "formal/FormulaReplay.lean", *inputs]},
    )
    (HERE / "lean_verification.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Audited {len(audited)} retained-OR declarations. Peak commit {report['peak_job_commit_bytes']} bytes.")
    print(f"Width-three replay: {replay}.")
    print(f"Formula replay: {compiler}.")


if __name__ == "__main__":
    main()
