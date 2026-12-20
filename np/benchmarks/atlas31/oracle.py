"""Independent truth tables for preprocessing, scopes, covers and reconstruction."""
from collections import Counter
import json
from itertools import combinations,product
from pathlib import Path
import random
import subprocess
import tempfile

from .census import BIN


def assignments(rows, variables):
    variables = tuple(variables)
    for bits in product((False,True),repeat=len(variables)):
        selected = frozenset(v if b else -v for v,b in zip(variables,bits))
        if all(selected.intersection(c) for c in rows):
            yield selected


def make_cases():
    # Full cube without unit premises, one surviving point, edge cases.
    n = 5
    table = list(product(*[(i,-i) for i in range(1,n+1)]))
    yield n,table
    yield n,table[1:]
    yield n,[(1,-1),(1,1),(1,-2),(2,3),(-3,4),(4,-5)]
    yield 2,[(),(1,)]
    yield 2,[(1,),(-1,)]
    yield 0,[]
    rng = random.Random(31)
    for _ in range(100):
        n = rng.randrange(2,10)
        yield n,[tuple(rng.choice((1,-1))*rng.randint(1,n) for _ in range(rng.randint(1,5)))
                 for _ in range(rng.randint(0,4*n))]
    # A 16-variable clique is outside the width cap. Attach two disjoint
    # pockets with shared boundary. Use arbitrary signed truth functions.
    for seed in range(32):
        head = [(x,y) for x,y in combinations(range(1,17),2)]
        for base in (17,22):
            variables = [*range(base,base+5),1,2,3]
            for a in range(8):
                allowed = (seed+base)>>a&1
                for b in range(32):
                    if allowed and b==a:
                        continue
                    head.append(tuple(-v if (b+32*a)>>i&1 else v for i,v in enumerate(variables)))
        rng.shuffle(head)
        yield 26,head


def scope(rows):
    return {abs(l) for c in rows for l in c}


def validate(rows,regions):
    touched = set()
    for inside,boundary,bits,cover in regions:
        private = set(inside)
        if not (5<=len(private)<=200 and len(boundary)<=10 and not touched.intersection(private)):
            raise ValueError("invalid or overlapping region")
        touched.update(private)
        local = [c for c in rows if any(abs(x) in private for x in c)]
        if scope(local)!=private.union(boundary) or private.intersection(boundary):
            raise ValueError("inexact boundary")
        connected = {inside[0]}
        for _ in inside:
            for c in local:
                vs = scope([c]) & private
                if vs & connected:
                    connected.update(vs)
        if connected!=private:
            raise ValueError("disconnected")
        def key(m):
            return sum(1<<i for i,v in enumerate(boundary) if v in m)
        actual = {key(m) for m in assignments(local,scope(local))}
        if len(bits)!=2**len(boundary) or actual!={i for i,b in enumerate(bits) if b=="1"}:
            raise ValueError("wrong projection")
        if not actual:
            continue
        if not scope(cover).issubset(boundary):
            raise ValueError("cover scope")
        recovered = {key(m) for m in assignments(cover,boundary)}
        if actual!=recovered:
            raise ValueError("inexact replacement")
        for c in cover:
            for lit in c:
                sub = set(c)-{lit}
                if all(sub.intersection(m) for m in assignments(cover,boundary)):
                    raise ValueError("nonprime clause")
    for inside,boundary,_,_ in regions:
        if touched.intersection(boundary):
            raise ValueError("selected interior touches another boundary")


def run():
    totals = Counter()
    with tempfile.TemporaryDirectory() as name:
        src = Path(name)/"tiny.cnf"
        for n,original in make_cases():
            src.write_text(f"p cnf {n} {len(original)}\n"+"".join(
                "".join(str(x)+" " for x in c)+"0\n" for c in original),encoding="ascii")
            output = subprocess.check_output([BIN,src,"debug"],text=True,timeout=10)
            totals["cases"] += 1
            if n<=10:
                models = list(assignments(original,range(1,n+1)))
            for line in output.splitlines():
                parts = line.split()
                if parts[0]=="stage":
                    rows,regions = [],[]
                elif parts[0]=="row":
                    rows.append(list(map(int,parts[1:])))
                elif parts[0]=="region":
                    cut = parts.index("0")
                    regions.append((list(map(int,parts[1:cut])),
                                    list(map(int,parts[cut+1:-2])),parts[-1],[]))
                elif parts[0]=="clause":
                    regions[-1][-1].append(list(map(int,parts[1:])))
                else:
                    t = json.loads(line)
                    if t.get("conflict"):
                        if n>10 or models:
                            raise ValueError("false root conflict")
                        totals["conflicts"] += 1
                        continue
                    if n<=10:
                        live = scope(rows)
                        signs = live.union(-x for x in live)
                        if {m & signs for m in models}!=set(assignments(rows,live)):
                            raise ValueError("preprocessing changed live solutions")
                        totals["preprocessing"] += 1
                    validate(rows,regions)
                    if t["profiled"]!=len(regions):
                        raise ValueError("missing region")
                    totals["regions"] += len(regions)
                    totals["local_unsat"] += t["unsat"]
                    totals["units"] += t["units"]
                    totals["binaries"] += t["bins"]
    return dict(totals)


if __name__=="__main__":
    print(json.dumps(run(),indent=2))
