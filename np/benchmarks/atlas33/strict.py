"""Independent check of Atlas structural LRAT, including deletion lines.

The proof is read twice to avoid indexing millions of irrelevant original
clauses. The first pass collects every input ID mentioned and every possible
opposite RAT pivot. We still inspect *every* original clause for these pivots.
Unknown proof features fail closed. No code from the native solver is used.
"""
from collections import defaultdict


def clauses(path, case):
    n, m = case["n"], case["m"]
    started = False
    count, row = 0, []
    with path.open("rb") as stream:
        for line in stream:
            fields = line.split()
            if not fields or fields[0] == b"c":
                continue
            if not started:
                if fields != [b"p", b"cnf", str(n).encode(), str(m).encode()]:
                    raise ValueError("unexpected DIMACS header")
                started = True
                continue
            for x in map(int, fields):
                if not x:
                    count += 1
                    yield tuple(row)
                    row = []
                elif abs(x) > n:
                    raise ValueError("literal outside header")
                else:
                    row.append(x)
    if not started or row or count != m:
        raise ValueError("invalid DIMACS length")


def steps(proof, m):
    proof.seek(0)
    last = m
    for line in proof:
        parts = line.split()
        if len(parts) < 3 or parts[-1] != b"0":
            raise ValueError("incomplete LRAT line")
        i = int(parts[0])
        if parts[1] == b"d":
            ids = tuple(map(int, parts[2:-1]))
            if i != last or not ids or min(ids) <= 0 or max(ids) > last:
                raise ValueError("bad deletion")
            yield i, None, ids
        else:
            data = tuple(map(int, parts[1:-1]))
            cut = data.index(0)
            row, hints = data[:cut], data[cut+1:]
            if i != last+1 or 0 in hints or len({abs(x) for x in row}) != len(row):
                raise ValueError("bad addition")
            last = i
            yield i, row, hints


def unit(row, hints, db):
    false = set(row)
    for offset, premise in enumerate(hints):
        if premise not in db:
            raise ValueError("missing or deleted premise")
        rest = set(db[premise]) - false
        if not rest:
            if offset+1 != len(hints):
                raise ValueError("hints after conflict")
            return
        if len(rest) != 1:
            raise ValueError("expected unit")
        x = rest.pop()
        if -x in false:
            raise ValueError("satisfied premise")
        false.add(-x)
    raise ValueError("missing conflict")


def check(rows, m, proof):
    needed, pivots = set(), set()
    for _, row, hints in steps(proof, m):
        needed.update(abs(h) for h in hints if abs(h) <= m)
        if row and (not hints or hints[0] < 0):
            pivots.add(-row[0])
    db = {}
    occurrences = defaultdict(dict)

    def put(i, row):
        db[i] = row
        for x in row:
            if x in pivots:
                occurrences[x][i] = None

    size = 0
    for size, row in enumerate(rows, 1):
        if size in needed or not pivots.isdisjoint(row):
            put(size, row)
    if size != m:
        raise ValueError("wrong number of clauses")

    counts = dict(rup=0, rat=0, pure=0, deleted=0, retained=len(db))
    closed = False
    for i, row, hints in steps(proof, m):
        if closed:
            raise ValueError("records after empty clause")
        if row is None:
            for j in hints:
                if j not in db:
                    raise ValueError("invalid deletion")
                for x in set(db.pop(j)):
                    if x in pivots:
                        del occurrences[x][j]
            counts["deleted"] += len(hints)
            continue
        if not row or (hints and hints[0] > 0):
            unit(row, hints, db)
            counts["rup"] += 1
        else:
            # Dicts preserve increasing insertion order, including after deletion.
            opposite = -row[0]
            offset = 0
            for other in occurrences[opposite]:
                if offset == len(hints) or hints[offset] != -other:
                    raise ValueError("omitted or unordered RAT partner")
                end = offset+1
                while end < len(hints) and hints[end] > 0:
                    end += 1
                resolvent = set(row[1:]) | (set(db[other]) - {opposite})
                chain = hints[offset+1:end]
                if not any(-x in resolvent for x in resolvent):
                    unit(resolvent, chain, db)
                elif chain:
                    raise ValueError("extra hints on tautological resolvent")
                offset = end
            if offset != len(hints):
                raise ValueError("unexpected RAT hint")
            counts["rat" if hints else "pure"] += 1
        put(i, row)
        closed = not row
    if not closed:
        raise ValueError("no refutation")
    return counts
