"""Cross-check the isolated Boolean-table portfolio and its Lean bounds."""
from hashlib import sha256
from itertools import product
import json
import os
from pathlib import Path
import re
import subprocess

from np.model import CNF
from np.optimality.memory import limit_memory, peak_memory
from np.research.boolean_tables.compiler import direct_tables
from np.transforms.constraints import sat_to_csp


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]


def sources():
    yield CNF(0, ())
    yield CNF(0, ((),))
    for n in range(1, 4):
        alphabet = tuple(range(-n, 0)) + tuple(range(1, n + 1))
        for width in range(4):
            for row in product(alphabet, repeat=width):
                yield CNF(n, (row,))
    all_eight = tuple(tuple(i if positive else -i for i, positive in enumerate(bits, 1))
                      for bits in product((False, True), repeat=3))
    for mask in range(256):
        yield CNF(3, tuple(row for i, row in enumerate(all_eight) if mask & (1 << i)))


def models(target):
    return {w for w in product(*target.domains) if target.accepts(w)}


def replay():
    profiles = worlds = reference_smaller = direct_smaller = 0
    for p in sources():
        direct = direct_tables(p)
        strict = direct_tables(p, tag=True)
        reference = sat_to_csp(p, source_id="3sat")
        valid = {tuple(map(int, w)) for w in product((False, True), repeat=p.nvars) if p.accepts(w)}
        assert models(direct) == valid
        assert models(strict) == {w + (tag,) for w in valid for tag in (0, 1)}
        assert models(reference.target) == {reference.encode(tuple(map(bool, w))) for w in valid}
        actual = direct.parameters
        r = [len(set(map(abs, row))) for row in p.clauses]
        counts = [2**arity - 1 + any(-lit in row for lit in row) for arity, row in zip(r, p.clauses)]
        assert actual["n"] == p.nvars and actual["c"] == len(p.clauses)
        assert actual["r_max"] == max(r, default=0) and actual["I"] == sum(r) and actual["T"] == sum(counts)
        assert actual["table_entries"] == sum(arity * count for arity, count in zip(r, counts))
        reference_size = reference.target.parameters
        assert all(actual[field] <= reference_size[field] for field in ("n", "c", "r_max", "I", "T"))
        reference_smaller += reference_size["table_entries"] < actual["table_entries"]
        direct_smaller += actual["table_entries"] < reference_size["table_entries"]
        profiles += 1
        worlds += sum(2**len(t.domains) for t in (direct, strict, reference.target))
    or3 = CNF(3, ((1, 2, 3),))
    keys = ("n", "c", "r_max", "T", "table_entries")
    direct = [direct_tables(or3).parameters[k] for k in keys]
    reference = [sat_to_csp(or3, source_id="3sat").target.parameters[k] for k in keys]
    assert direct == [3, 1, 3, 7, 21] and reference == [4, 2, 3, 7, 18]
    assert reference_smaller and direct_smaller
    return dict(profiles=profiles, target_worlds=worlds, reference_smaller_cells=reference_smaller,
                direct_smaller_cells=direct_smaller, example_fields=keys, example_direct=direct,
                example_reference=reference)


def audit(formal):
    source = formal / "NPFormal/CSP/BooleanTables.lean"
    code = source.read_text(encoding="utf-8")
    assert not re.search(r"\b(sorry|admit|sorryAx|native_decide)\b|^\s*(axiom|unsafe|partial)\b|\bdecide\s+\+native",
                         code, re.M)
    names = re.findall(r"^(?:def|theorem|structure) (\w+)", code, re.M)
    pin = (formal / "lean-toolchain").read_text(encoding="utf-8").strip().replace("/", "--").replace(":", "---")
    lean = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan")) / "toolchains" / pin / "bin"
    lean /= "lean.exe" if os.name == "nt" else "lean"
    env = dict(os.environ, LEAN_PATH=str(formal / ".lake/build/lib/lean"))
    text = code + "\n" + "\n".join(f"#print axioms NPFormal.BooleanTables.{name}" for name in names)
    result = subprocess.run([str(lean), "-j", "1", "--stdin"], input=text, env=env, timeout=120,
                            capture_output=True, text=True, encoding="utf-8")
    assert result.returncode == 0, result.stdout + result.stderr
    checked = {name: axioms.split(", ") if axioms else [] for name, axioms in re.findall(
        r"'NPFormal\.BooleanTables\.(\w+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
        result.stdout)}
    assert set(checked) == set(names)
    assert all(set(axioms) <= {"propext", "Classical.choice", "Quot.sound"} for axioms in checked.values())
    return checked


def main():
    memory = limit_memory(1100)
    formal = ROOT / "np/formal"
    baseline = formal / "verification.json"
    current = json.loads(baseline.read_text(encoding="utf-8"))
    assert current["successful"] and all(sha256((formal.parent / p).read_bytes()).hexdigest() == h
                                         for p, h in current["sha256"].items())
    results = replay()
    declarations = audit(formal)
    files = (baseline, formal / "NPFormal/CSP/BooleanTables.lean", HERE / "compiler.py", Path(__file__).resolve(),
             ROOT / "np/families/csp.py", ROOT / "np/transforms/constraints.py")
    evidence = dict(successful=True, canonical_admission=True, adds_lean_coverage=False,
                    scoped_arity_and_tuple_minima=True,
                    memory=memory, peak_job_commit_bytes=peak_memory(), audited_declarations=declarations,
                    sha256={p.relative_to(ROOT).as_posix(): sha256(p.read_bytes()).hexdigest() for p in files}, **results)
    (HERE / "verification.json").write_text(json.dumps(evidence, indent=2) + "\n", encoding="utf-8")
    print(results)
    print(f"Audited {len(declarations)} Lean declarations. Peak commit {evidence['peak_job_commit_bytes']} bytes.")


if __name__ == "__main__":
    main()
