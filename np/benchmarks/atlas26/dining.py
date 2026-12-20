"""Test the simultaneous choice, mutex and parity relaxation of one retired input."""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from np.benchmarks.atlas21.normalize import profile, quotient, unit_reduce
from np.benchmarks.atlas24.census import selected
from np.native_sat.route import BINARIES

ITEM = next(i for i in selected() if i["gbd"].startswith("744199df"))


def relax(rows):
    adj = defaultdict(list)
    tables = Counter()
    def key(c):
        return tuple(sorted(map(abs, c))), sum(x > 0 for x in c) % 2

    for c in rows:
        if len(c) == 2:
            a, b = c
            adj[-a].append(b)
            adj[-b].append(a)
        if len(c) == 3:
            tables[key(c)] += 1
    # Keep only reachability queries actually needed by positive demands.
    want = defaultdict(set)
    for c in rows:
        if len(c) >= 3:
            for a, b in combinations(c, 2):
                want[a].add(-b)
    for a, targets in want.items():
        seen, queue = {a}, [a]
        for x in queue:
            for y in adj.get(x, ()):
                if y not in seen:
                    queue.append(y)
                    seen.add(y)
        targets.intersection_update(seen)
    eo = [c for c in rows if len(c) >= 3 and
          all(-b in want[a] for a, b in combinations(c, 2))]
    degree = Counter(abs(x) for c in eo for x in c)
    core = sorted(set(eo).union(c for c in rows if len(c) != 3 or tables[key(c)] == 4))
    omitted = sorted(set(rows) - set(core))
    edges = {tuple(sorted(c)) for c in rows if len(c) == 2}
    # For (x y z), the edges (-x -y), (-x -z) define x = !y AND !z.
    centers = Counter(sum(all(tuple(sorted((-x, -y))) in edges for y in c if y != x)
                          for x in c) for c in omitted)
    return core, dict(eo=len(eo), eo_degrees=dict(sorted(Counter(degree.values()).items())),
                      eo_components=components(eo), components=components(core),
                      omitted_by_gate_centers=dict(centers), rows=len(core), retained=profile(core))


def components(rows):
    """Variable sizes of the connected components of the clause hypergraph."""
    parent = {}
    def root(x):
        while parent.setdefault(x, x) != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    for row in rows:
        first = root(abs(row[0]))
        for y in row[1:]:
            parent[root(abs(y))] = first
    sizes = Counter(root(x) for x in parent)
    return dict(sorted(Counter(sizes.values()).items()))


def inspect(path, replay=None):
    raw = path.read_bytes()
    if sha256(raw).hexdigest() != ITEM["sha256"]:
        raise ValueError("unexpected dining input")
    rows = [tuple(map(int, line.split()[:-1])) for line in raw.splitlines()
            if line.strip() and line[:1] not in (b"p", b"c")]
    fixed, reduced = unit_reduce(rows)
    aliases, normal = quotient(reduced)
    normal.sort()
    core, stats = relax(normal)
    n = ITEM["n"]
    if replay is None:
        with tempfile.TemporaryDirectory() as tmp:
            src = Path(tmp)/"relax.cnf"
            src.write_bytes((f"p cnf {n} {len(core)}\n" +
                             "".join(" ".join(map(str, c))+" 0\n" for c in core)).encode())
            result = subprocess.run([BINARIES["cadical"], "-q", "--modelalllits", src],
                                    capture_output=True, timeout=5)
            if result.returncode != 10:
                raise RuntimeError(result.returncode, result.stderr[:100])
            true = {int(x) for line in result.stdout.splitlines() if line.startswith(b"v ")
                    for x in line.split()[1:] if int(x) > 0}
            replay = hex(sum(1 << (x-1) for x in true))
    bits = int(replay, 16)
    def holds(c):
        return any(bool(bits >> (abs(x)-1) & 1) == (x > 0) for x in c)
    if bits < 0 or bits.bit_length() > n or not all(map(holds, core)):
        raise ValueError("invalid relaxation witness")
    return dict(gbd=ITEM["gbd"], sha256=ITEM["sha256"], fixed=fixed, aliases=aliases,
                normalized=profile(normal), relaxation=stats, false_rows=sum(not holds(c) for c in normal),
                relaxation_model=replay)


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[2] == "--replay":
        saved = json.loads(Path(__file__).with_name("dining.json").read_bytes())
        replayed = inspect(Path(sys.argv[1]), saved["relaxation_model"])
        if json.loads(json.dumps(replayed)) != saved:
            raise ValueError("dining diagnostic changed")
        print("Verified the relaxation witness and all counts.")
    else:
        print(json.dumps(inspect(Path(sys.argv[1])), indent=2))
