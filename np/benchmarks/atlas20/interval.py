"""Audit disjoint signed choices independently and replay the automatic LRAT frontend."""
import argparse
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import tempfile
from time import perf_counter

from np.benchmarks.atlas13.long_run import HERE, base
from np.native_sat import route
from np.native_sat.rewrite.run import screen


def matching(neighbors):
    """Hopcroft–Karp. Return a maximum matching and alternating-reachable rows."""
    n = len(neighbors)
    nil = n
    left, right = {}, {}
    while True:
        queue = [i for i in range(n) if i not in left]
        dist = {i: 0 for i in queue}
        for i in queue:
            if dist[i] >= dist.get(nil, n+1):
                continue
            for j in neighbors[i]:
                r = right.get(j, nil)
                if r not in dist:
                    dist[r] = dist[i] + 1
                    if r != nil:
                        queue.append(r)
        if nil not in dist:
            return left, set(queue)

        def extend(i):
            if i == nil:
                return True
            for j in neighbors[i]:
                r = right.get(j, nil)
                if dist.get(r) == dist[i]+1 and extend(r):
                    left[i], right[j] = j, i
                    return True
            dist[i] = n+1
            return False

        for i in queue:
            if i not in left:
                extend(i)


def census(clauses, *, deletions=False):
    rows = {k: c for k, c in enumerate(clauses, 1) if len(c) != 2}
    own = {x: i for i, row in rows.items() for x in row}
    variables = set(map(abs, own))
    if len(variables) != sum(map(len, rows.values())) or any(not row for row in rows.values()):
        raise ValueError("expected nonempty variable-disjoint rows")
    adj = {x: set() for x in own}
    ignored, outside, used = [], set(), 0
    for clause in clauses:
        if len(clause) != 2:
            continue
        x, y = (-v for v in clause)
        if x not in own or y not in own or x == y:
            ignored.append(clause)
            outside.update(v for v in clause if abs(v) not in variables)
        else:
            adj[x].add(y)
            adj[y].add(x)
            used += 1
    # Extra clauses are harmless to UNSAT. Check separately whether a matching
    # also extends to a model by setting pure outside literals.
    pure = {x for x in outside if -x not in outside}
    classes, col = [], {}
    for x in own:
        if x in col:
            continue
        group = adj[x] | {x}
        if (len({own[v] for v in group}) != len(group) or
                any(adj[v] != group-{v} for v in group)):
            raise ValueError("missing pair exclusion or repeated slot in row")
        col.update(dict.fromkeys(group, len(classes)))
        classes.append(group)
    graph = [frozenset(col[x] for x in row) for row in rows.values()]
    pairs, core = matching(graph)
    cols = set().union(*(graph[i] for i in core))
    if (len(set(pairs.values())) != len(pairs) or any(v not in graph[i] for i,v in pairs.items())
            or len(pairs) != len(rows)-len(core)+len(cols)):
        raise ValueError("primal and Hall bounds disagree")
    nonunit = [r for r in graph if len(r)>1]
    units = len(rows)-len(nonunit)
    ids = list(rows)
    if deletions:
        return check_deletions(clauses, list(rows.values()), ids, col, graph, pure, core)
    return dict(rows=len(rows), columns=len(classes), choices=len(own), units=units,
                pure_outside=len(pure), ignored=len(ignored), used=used,
                pure_cover=all(pure.intersection(c) for c in ignored),
                max_degree=max(map(len, classes), default=0), wide=sum(len(r)>64 for r in graph),
                matched=len(pairs), matched_without_units=len(matching(nonunit)[0]),
                core_ids=sorted(ids[i] for i in core), slots=len(cols),
                occupied=sum(len(graph[i]) for i in core),
                missing_pairs=sum(graph[i].isdisjoint(graph[j]) for i,j in combinations(core, 2)))


def check_deletions(clauses, rows, ids, col, graph, pure, core):
    """Produce a complete signed model after deleting each single core demand.

    These are independent controls on the original CNF, including every
    ignored clause. Positive variables are stored in the true set. All
    other variables are false, including unused declared variables.
    """
    digest = sha256()
    checked = units = 0
    for i in sorted(core):
        dropped = ids[i]
        keep = [j for j in range(len(rows)) if j != i]
        left, _ = matching([sorted(graph[j]) for j in keep])
        if len(left) != len(keep):
            raise ValueError(f"removing {dropped} left an unmatched demand")
        selected = {next(x for x in rows[j] if col[x] == left[a]) for a,j in enumerate(keep)}
        positive = {x for x in pure if x > 0}
        for row in rows:
            positive.update(abs(x) for x in row if (x in selected) == (x > 0))
        for k, clause in enumerate(clauses, 1):
            for x in clause:
                if (abs(x) in positive) == (x > 0):
                    break
            else:
                if k != dropped:
                    raise ValueError(f"deletion {dropped} also violated {k}")
                checked += 1
        units += len(rows[i]) == 1
        digest.update((str(dropped)+" "+" ".join(map(str, sorted(positive)))+" 0\n").encode())
    if checked != len(core):
        raise ValueError("a removed clause was satisfied")
    return dict(deletions=checked, units=units, sha256=digest.hexdigest())


def read(path):
    row = []
    with path.open("rb") as f:
        for line in f:
            if line.lstrip()[:1] in (b"p", b"c"):
                continue
            for x in map(int, line.split()):
                if x:
                    row.append(x)
                else:
                    yield tuple(row)
                    row = []
    if row:
        raise ValueError("incomplete clause")


def replay(case, path):
    if route.sha(path) != case["sha256"]:
        raise ValueError("input mismatch")
    clauses = list(read(path))
    if len(clauses) != case["m"]:
        raise ValueError("clause mismatch")
    audit = census(clauses)
    with tempfile.TemporaryDirectory() as name:
        dest = Path(name)
        start = perf_counter()
        cap, _ = screen(path)
        status, end, st = route.attempt("front", path, dest, start+cap, 0)
        if status != "UNSAT" or st["path"] != "component-hall":
            raise ValueError((case["gbd"], status, st))
        proof = dest/"proof"
        check = perf_counter()
        route.verify_lrat(path, proof, timeout=60)
        check_s = perf_counter()-check
        with proof.open("rb") as f:
            steps = sum(1 for _ in f)
        if (steps, st["groups"], st["columns"], st["hall"]) != (
                st["proof_steps"], audit["rows"], audit["columns"], len(audit["core_ids"])):
            raise ValueError("witness mismatch")
        return dict(gbd=case["gbd"], audit=audit, path=st["path"], cap=cap,
                    seconds=end-start, check_s=check_s, status="VERIFIED", steps=steps,
                    fresh=st["sparse_cells"], size=proof.stat().st_size, sha256=route.sha(proof))


def panel():
    return [c for i in [0,1] for c in json.loads((HERE/f"long_inputs{i}.json").read_bytes())["instances"]
            if c["family"] == "interval-matching"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--deletions", action="store_true", help="check single-demand SAT controls")
    args = parser.parse_args()
    cases = sorted(panel(), key=lambda c: c["gbd"])
    if args.deletions:
        evidence = {}
        for case in cases:
            src = base.cnf(case["gbd"])
            if route.sha(src) != case["sha256"]:
                raise ValueError("input mismatch")
            evidence[case["gbd"]] = census(list(read(src)), deletions=True)
    else:
        results = [replay(c, base.cnf(c["gbd"])) for c in cases]
        evidence = dict(front=route.sha(route.FRONT), checker=route.sha(route.checker(True)), cases=results)
    print(json.dumps(evidence, indent=2))
