"""Try each polarity independently by RUP in the unmodified input formula."""
from collections import defaultdict, deque
import hashlib
import json
from pathlib import Path

from np.benchmarks.atlas08.run import save
from np.benchmarks.atlas33.strict import clauses, unit
from np.benchmarks.blind25.data import cnf
from np.native_sat.build import sha
from .inputs import cases


class Original:
    def __init__(self, rows):
        self.db = [None]
        self.occ = defaultdict(list)
        self.units = []
        for i, row in enumerate(rows, 1):
            row = tuple(dict.fromkeys(row))
            self.db.append(row)
            if len(row) <= 1:
                self.units.append(i)
            for x in row:
                self.occ[x].append(i)

    def proof(self, clause):
        # No learned premises, prior equivalences or recovered gate assumptions.
        queue = deque(self.units)
        false = set(clause)
        trail = []
        for x in clause:
            queue.extend(self.occ[x])
        while queue:
            i = queue.popleft()
            row = self.db[i]
            rest = [x for x in row if x not in false]
            if not rest:
                needed = set(row)
                hints = [i]
                for x, j in reversed(trail):
                    if -x in needed:
                        hints.append(j)
                        needed.update(self.db[j])
                hints.reverse()
                # Replay independently on the original clause IDs.
                unit(clause, hints, {j:self.db[j] for j in hints})
                return hints
            if len(rest) == 1 and -rest[0] not in false:
                x = rest[0]
                false.add(-x)
                trail.append((x, i))
                queue.extend(self.occ[-x])
        return []


def audit(record):
    c = cases[record["index"]]
    src = cnf(c["gbd"])
    if c["gbd"] != record["gbd"] or sha(src) != c["sha256"]:
        raise ValueError("input drift")
    oracle = Original(clauses(src, c))
    pairs = []
    digest = hashlib.sha256()
    step = c["m"]
    for probe in record["probes"]:
        a, b = probe["a"], probe["b"]
        pair = []
        for clause in ((-a,b), (a,-b)):
            hints = oracle.proof(clause)
            if hints:
                step += 1
                line = " ".join(map(str, (step,*clause,0,*hints,0)))+"\n"
                digest.update(line.encode("ascii"))
            pair.append(len(hints))
        pairs.append(pair)
    return dict(gbd=c["gbd"], hints=pairs, prefix_sha256=digest.hexdigest())


if __name__ == "__main__":
    study = Path("study.json")
    records = json.loads(study.read_bytes())["records"]
    results = []
    for r in records:
        if r["probes"] and cases[r["index"]]["m"] <= 3_000_000:
            results.append(audit(r))
            print(r["index"],flush=True)
    save(Path("original.json"),dict(study=sha(study), runner=sha(Path(__file__)), records=results))
