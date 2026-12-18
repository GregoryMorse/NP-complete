"""Independently reconstruct the nested-switch family and count an emitted LRAT."""
from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path
import sys

from np.native_sat.build import sha


def cascade(k, rounds):
    """States use lexicographic triples. The symmetric guards use triangular IDs."""
    if k < 3 or rounds < 1:
        raise ValueError("use at least three alternatives and one round")

    def state(t, a, b, c):
        return 1 + ((t*k + a)*k + b)*k + c

    states = (3*rounds+1)*k**3
    triangle = k*(k+1)//2
    switches = (1+k+k*k)*rounds
    rows = [[state(0, 0, b, 0)] for b in range(k)]
    rows.extend([[-state(3*rounds, a, 0, c)] for a, c in product(range(k), repeat=2)])
    for t in range(3*rounds):
        axis = 2-t%3
        first = (t//3)*(1+k+k*k) + sum(k**i for i in range(axis))
        guards = {}
        for index, prefix in enumerate(product(range(k), repeat=axis)):
            start = states + (first+index)*triangle
            for j in range(k):
                for i in range(j+1):
                    guards[prefix,i,j] = guards[prefix,j,i] = start + j*(j+1)//2 + i+1
            for i in range(k):
                row = [guards[prefix,i,j] for j in range(k)]
                rows.append(row)
                rows.extend([[-x,-y] for x,y in combinations(row,2)])
        for src in product(range(k),repeat=3):
            for j in range(k):
                dst = src[:axis]+(j,)+src[axis+1:]
                rows.append([-guards[src[:axis],src[axis],j],-state(t,*src),state(t+1,*dst)])
    return states + switches*triangle, rows


def cost(k, d):
    local = k*(k+1)
    reindex = local+k
    fork = k*(3+k)+1
    merge = k*(1+2*k)
    first = 1+k+local+reindex+fork+3
    repeat = k*(local+reindex+fork)+merge+3
    return first+(d-1)*repeat+k+1


def audit(cnf, proof):
    here = Path(__file__).resolve().parent
    sample = next(x for x in json.loads((here/"retired.json").read_bytes())
                  if x["input"]["family"]=="equivalence-chain-principle")
    if sha(cnf)!=sample["input"]["sha256"] or sha(proof)!=sample["score"]["sha256"]:
        raise ValueError("expected the archived input and proof digests")
    n, rows = cascade(7, 7)
    expected = Counter(tuple(sorted(r)) for r in rows)
    actual = Counter()
    widths = {}
    with cnf.open() as f:
        for line in f:
            if not line.strip() or line.startswith("c"):
                continue
            if line.startswith("p"):
                if line.split()!=["p","cnf",str(n),str(len(rows))]:
                    raise ValueError("header mismatch")
                continue
            *xs, end = map(int,line.split())
            if end:
                raise ValueError("need one clause per line")
            widths[len(widths)+1] = len(xs)
            actual[tuple(sorted(xs))] += 1
    if actual!=expected:
        raise ValueError(f"{sum((expected-actual).values())} missing clauses")
    extra = set()
    maximum = additions = 0
    used = set()
    with proof.open() as f:
        for line in f:
            i, *line = map(int,line.split())
            additions += 1
            if i!=len(rows)+additions or line[-1]!=0:
                raise ValueError("expected contiguous LRAT additions")
            split = line.index(0)
            clause, hints = line[:split], line[split+1:-1]
            used.update(abs(h) for h in hints if 0<abs(h)<=len(rows))
            extra.update(abs(x) for x in clause if abs(x)>n)
            maximum = max(maximum,len(clause))
    if clause or additions!=cost(7,7) or len(extra)!=344:
        raise ValueError("trace disagrees with cover recurrence")
    return dict(n=n, m=len(rows), exact_multiset=True, additions=additions, fresh=len(extra),
                max_width=maximum, input_hint_widths=dict(sorted(Counter(
                    widths[i] for i in used).items())),
                sha256=sha(proof), bytes=proof.stat().st_size)


def slice_rup(proof, output):
    """Retain every definition and all transitive hint dependencies.

    Only for this contiguous, additions-only text trace. Never drop RAT
    lines, even when they are not cited by the final contradiction.
    """
    lines = []
    with proof.open() as f:
        for line in f:
            i, *rest = map(int,line.split())
            clause = rest[:rest.index(0)]
            hints = rest[len(clause)+1:-1]
            if rest[-1]!=0 or (lines and i!=lines[-1][0]+1) or any(abs(h)>=i or not h for h in hints):
                raise ValueError("unexpected proof shape")
            lines.append((i,clause,hints))
    if lines[-1][1]:
        raise ValueError("missing final empty clause")
    needed = {lines[-1][0]}
    for i,_,hints in reversed(lines):
        if i in needed or not hints or min(hints)<0:
            needed.add(i)
            needed.update(map(abs,hints))
    start = lines[0][0]
    keep = [line for line in lines if line[0] in needed]
    translate = {i:j for j,(i,_,_) in enumerate(keep,start)}
    def mapped(h):
        if abs(h)<start:
            return h
        return translate[abs(h)]*(1 if h>0 else -1)
    with output.open("x",newline="\n") as f:
        for i,clause,hints in keep:
            print(translate[i],*clause,0,*map(mapped,hints),0,file=f)
    return dict(additions=len(keep),max_width=max(len(c) for _,c,_ in keep),
                sha256=sha(output),bytes=output.stat().st_size)


def replay(cnf,proof):
    """Verify both streams independently against the retired input."""
    from np.native_sat.bench import verify_lrat
    import tempfile
    result = audit(cnf,proof)
    verify_lrat(cnf,proof,timeout=30)
    with tempfile.TemporaryDirectory() as tmp:
        shorter = Path(tmp)/"sliced.lrat"
        result["offline_slice"] = slice_rup(proof,shorter)
        verify_lrat(cnf,shorter,timeout=30)
    return result


if __name__=="__main__":
    print(json.dumps(replay(*map(Path,sys.argv[1:])), indent=2))
