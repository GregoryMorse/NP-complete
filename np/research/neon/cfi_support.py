"""Inspect signed binary-exclusion CNFs without a CDCL solver (Python 3.10+)."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import sys
import time


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b


def load_cnf(path):
    """Normalize each variable so all long literals are positive, all binary negative."""
    digest = hashlib.sha256()
    n = m = None
    seen = 0
    rows = []
    current = []
    with path.open("rb") as f:
        for line in f:
            digest.update(line)
            words = line.split()
            if not words or words[0] == b"c":
                continue
            if words[0] == b"p":
                if n is not None or len(words)!=4 or words[1]!=b"cnf":
                    raise ValueError("invalid DIMACS header")
                n,m = map(int,words[2:])
                if not 0 <= n <= 20000 or m < 0:
                    raise ValueError("invalid size or matrix budget exceeded")
                stride = (n+7)//8
                packed = [bytearray(stride) for _ in range(n)]
                polarity = [0]*n
                continue
            if n is None:
                raise ValueError("missing header")
            for word in words:
                l = int(word)
                if abs(l)>n:
                    raise ValueError("literal out of range")
                if l:
                    current.append(l)
                    continue
                seen += 1
                binary = len(current)==2
                for lit in current:
                    v = abs(lit)-1
                    sign = -lit if binary else lit
                    if polarity[v] and polarity[v]!=sign:
                        raise ValueError(f"inconsistent orientation at clause {seen}")
                    polarity[v] = sign
                if binary:
                    a,b = abs(current[0])-1,abs(current[1])-1
                    packed[a][b>>3] |= 1 << (b&7)
                    packed[b][a>>3] |= 1 << (a&7)
                else:
                    row = 0
                    for lit in current:
                        row |= 1 << (abs(lit)-1)
                    rows.append(row)
                current.clear()
    if current or seen!=m or n is None:
        raise ValueError("incomplete input")
    matrix = [int.from_bytes(row,"little") for row in packed]
    meta = dict(sha256=digest.hexdigest(),variables=n,clauses=m,binary_clauses=m-len(rows),
                coverage_rows=len(rows),packed_bytes=n*stride)
    return rows,matrix,meta


def edge_count(alive,excl):
    # Number of distinct undirected exclusions. Include diagonal units once.
    degree = sum((alive & excl[v]).bit_count() for v in bits(alive))
    loops = sum((excl[v]>>v)&1 for v in bits(alive))
    return (degree+loops)//2


def prune(alive,rows,excl):
    """Synchronous application of the single-literal rule to a fixed point."""
    removed = []
    while True:
        live = [r & alive for r in rows]
        if 0 in live:
            return alive,removed,True
        dead = 0
        for x in bits(alive):
            support = alive & ~excl[x]
            if not (support>>x & 1) or any(not (r & support) for r in live):
                dead |= 1<<x
        if not dead:
            return alive,removed,False
        alive ^= dead
        removed.append(dead.bit_count())


def pair_pass(alive,rows,excl):
    """For each row R and x, intersect the exclusions of every y supporting x.

    The intersection contains precisely those z with no joint support in R.
    Cache only within one row. Updates are simultaneous and symmetric.
    """
    vertices = list(bits(alive))
    allowed = [0]*len(excl)
    delta = [0]*len(excl)
    for x in vertices:
        allowed[x] = alive & ~excl[x]
    for r in rows:
        cache = {}
        for x in vertices:
            support = r & allowed[x]
            common = cache.get(support)
            if common is None:
                if not support:
                    raise ValueError("pair pass requires unary closure")
                common = alive
                for y in bits(support):
                    common &= excl[y]
                    if not common:
                        break
                cache[support] = common
            delta[x] |= common & allowed[x]
    count = 0
    for x in vertices:
        if delta[x]>>x & 1:
            raise ValueError("unexpected diagonal")
        count += delta[x].bit_count()
        excl[x] |= delta[x]
    if count%2:
        raise ValueError("asymmetric updates")
    return count//2


def binary_scc(alive,rows,excl):
    """Check only the residual clauses of width <= 2 by Kosaraju.

    Variables absent from all short positive clauses may be set false in
    this relaxation. The transpose uses contraposition. A single implication
    from x to -x does not establish a contradiction.
    """
    pos = {}
    for r in rows:
        r &= alive
        if not r:
            return dict(contradiction=True,empty_row=True,variables=0)
        if r.bit_count()>2:
            continue
        a = (r & -r).bit_length()-1
        b = r.bit_length()-1
        pos[a] = pos.get(a,0) | 1<<b
        pos[b] = pos.get(b,0) | 1<<a
    subset = sum(1<<v for v in pos)
    def neighbors(lit,reverse):
        u = -lit if reverse else lit
        i = abs(u)-1
        mask = (excl[i] & subset) if u>0 else pos[i]
        sign = -1 if (u>0) != reverse else 1
        return (sign*(j+1) for j in bits(mask))
    def visit(root,seen,reverse,post):
        seen.add(root)
        stack = [(root,neighbors(root,reverse))]
        while stack:
            v,it = stack[-1]
            w = next(it,None)
            if w is None:
                stack.pop()
                post.append(v)
            elif w not in seen:
                seen.add(w)
                stack.append((w,neighbors(w,reverse)))
    order,seen = [],set()
    for i in pos:
        for u in (i+1,-i-1):
            if u not in seen:
                visit(u,seen,False,order)
    seen.clear()
    for u in reversed(order):
        if u not in seen:
            part = []
            visit(u,seen,True,part)
            if len(set(map(abs,part)))<len(part):
                return dict(contradiction=True,empty_row=False,variables=len(pos))
    return dict(contradiction=False,empty_row=False,variables=len(pos))


def inspect(rows,original,limit):
    alive = (1<<len(original))-1
    excl = original.copy()
    history = []
    for step in range(limit+1):
        start = time.perf_counter()
        alive,removed,conflict = prune(alive,rows,excl)
        unary_time = time.perf_counter()-start
        widths = [(r&alive).bit_count() for r in rows]
        status = binary_scc(alive,rows,excl)
        info = dict(round=step,unary_seconds=round(unary_time,6),unary_deletions=removed,
                    alive=alive.bit_count(),widths=dict(sorted(Counter(widths).items())),
                    original_exclusions=edge_count(alive,original),
                    total_exclusions=edge_count(alive,excl),binary_scc=status)
        history.append(info)
        if conflict or status["contradiction"]:
            reason = "empty row" if conflict else "binary contradiction"
            break
        if step==limit:
            reason = "pair round cap"
            break
        start = time.perf_counter()
        info["new_pair_exclusions"] = pair_pass(alive,rows,excl)
        info["pair_seconds"] = round(time.perf_counter()-start,6)
        if not info["new_pair_exclusions"]:
            reason = "fixed point"
            break
    return dict(rounds=history,stop=reason)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cnf",type=Path)
    parser.add_argument("--rounds",type=int,default=32)
    parser.add_argument("--sha256")
    args = parser.parse_args()
    if args.rounds<0:
        parser.error("negative round count")
    start = time.perf_counter()
    rows,excl,meta = load_cnf(args.cnf)
    if args.sha256 and meta["sha256"]!=args.sha256:
        raise ValueError("wrong input")
    load_seconds = time.perf_counter()-start
    distinct = edge_count((1<<len(excl))-1,excl)
    report = dict(input=meta,distinct_exclusions=distinct,load_seconds=round(load_seconds,6),
                  script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                  python=sys.version.split()[0],**inspect(rows,excl,args.rounds))
    if sys.platform=="linux":
        import resource
        report["max_rss_bytes"] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss*1024
    print(json.dumps(report,indent=2))


if __name__=="__main__":
    main()
