"""Independent matching diagnostic on a disjoint-row unit residual.

No removals from this program enter the certificate. For the case study,
run on the unit prefix already replayed by support_study.
"""
import argparse
from array import array
from collections import Counter, defaultdict, deque
import json
from pathlib import Path

from np.research.neon.support_residual import clauses, units


def load(src, prefix):
    _, _, fixed = units(src, prefix)
    rows = []
    adj = defaultdict(lambda: array("i"))
    for row in clauses(src):
        if len(row) == 2:
            x, y = (-row[0], -row[1])
            if -x not in fixed and -y not in fixed:
                adj[x].append(y)
                adj[y].append(x)
        elif 3 <= len(row) <= 256:
            if any(x in fixed for x in row):
                raise ValueError("unexpected satisfied choice row")
            rows.append([x for x in row if -x not in fixed])
        else:
            raise ValueError("expected only choices and exclusions")
    return rows, adj


def recover(rows, adj):
    # A sole blocked alternative in another row suggests a shared target.
    # Reject the interpretation unless each whole group is a verified clique.
    owner = {x: i for i, row in enumerate(rows) for x in row}
    if (len(set(map(abs, owner))) != sum(map(len, rows))
            or set(adj) != set(owner)):
        raise ValueError("expected disjoint signed rows")
    parent = {x: x for x in owner}

    def find(x):
        while x != parent[x]:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for x, neighbors in adj.items():
        one = {}
        for y in neighbors:
            j = owner[y]
            one[j] = None if j in one else y
        for y in one.values():
            if y:
                parent[find(x)] = find(y)
    cols = defaultdict(set)
    target = {x: find(x) for x in owner}
    for x, c in target.items():
        cols[c].add(x)
    if len(cols) != len(rows):
        raise ValueError("expected a balanced assignment")
    for group in cols.values():
        if len({owner[x] for x in group}) != len(group):
            raise ValueError("duplicate row in target group")
        for x in group:
            if not (group-{x}).issubset(adj[x]):
                raise ValueError("unverified exclusion clique")
    return owner, target, cols


def matching_filter(rows, target):
    matched = {}

    def augment(i, seen):
        for x in rows[i]:
            c = target[x]
            if c in seen:
                continue
            seen.add(c)
            if c not in matched or augment(matched[c], seen):
                matched[c] = i
                return True
        return False

    if not all(augment(i, set()) for i in range(len(rows))):
        raise ValueError("no perfect matching")

    def reachable(i):
        seen, pending = {i}, [i]
        while pending:
            for x in rows[pending.pop()]:
                j = matched[target[x]]
                if j not in seen:
                    pending.append(j)
                    seen.add(j)
        return seen

    # An unmatched edge belongs to some perfect matching iff it closes
    # an alternating cycle with respect to the chosen perfect matching.
    reach = [reachable(i) for i in range(len(rows))]
    return [[x for x in row if i in reach[matched[target[x]]]]
            for i, row in enumerate(rows)]


def unary(rows, owner, adj):
    pending = deque(range(len(rows)))
    while pending:
        r = rows[pending.popleft()]
        blocked = set(adj[r[0]])
        for x in r[1:]:
            blocked.intersection_update(adj[x])
            if not blocked:
                break
        for x in blocked:
            i = owner[x]
            if x in rows[i]:
                rows[i].remove(x)
                if not rows[i]:
                    raise ValueError("empty domain")
                pending.append(i)


def summary(rows):
    return dict(choices=sum(map(len, rows)), widths=dict(sorted(Counter(map(len, rows)).items())))


def inspect(rows, adj, certificate=None):
    owner, target, cols = recover(rows, adj)
    result = dict(unary=summary(rows), columns=summary(cols.values()), rounds=[])
    while True:
        before = sum(map(len, rows))
        rows = matching_filter(rows, target)
        stage = {"matching": summary(rows)}
        unary(rows, owner, adj)
        stage["propagated"] = summary(rows)
        result["rounds"].append(stage)
        if sum(map(len, rows)) == before:
            if certificate is not None:
                # The support section ends before the first projected XOR clause.
                with certificate.open("rb") as f:
                    for line in f:
                        words = line.split()
                        width = words.index(b"0")-1
                        if width > 2:
                            break
                        if width == 1:
                            owner.pop(-int(words[1]), None)
                result["matches_certificate"] = set(owner) == {x for r in rows for x in r}
            return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("prefix", type=Path)
    parser.add_argument("--compare-lrat", type=Path)
    args = parser.parse_args()
    print(json.dumps(inspect(*load(args.input, args.prefix), certificate=args.compare_lrat), indent=2))
