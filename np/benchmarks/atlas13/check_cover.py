"""Check the exact LP obstruction on the retired four-set covering example."""
from collections import Counter
from fractions import Fraction
import json
from pathlib import Path
import sys

from .replay import HERE, locked, sha


def propagate(rows, k):
    chosen = {x if x<=k else -x for x in range(1,64)}
    while True:
        before = len(chosen)
        for row in rows:
            live = [x for x in row if -x not in chosen]
            if not live:
                return False
            if len(live)==1:
                chosen.add(live[0])
        if len(chosen)==before:
            if not all(chosen.intersection(r) for r in rows):
                raise ValueError("partial assignment")
            return True


def verify(src):
    case = next(c for c in locked() if c["gbd"].startswith("166e1e5a"))
    if sha(src)!=case["sha256"]:
        raise ValueError("different instance")
    rows = [list(map(int,l.split()[:-1])) for l in src.read_text().splitlines()
            if l and l[0] not in "pc"]
    cover = [r for r in rows if len(r)==4 and min(r)>0]
    if (len(cover)!=308 or rows[-308:]!=cover or
            any(len(set(r))!=4 or max(r)>63 for r in cover)):
        raise ValueError("unexpected cover")
    # x_i = 1/4 meets every cover inequality with equality.
    # A nonnegative weighted sum recovers each x_i with coefficient one.
    coeff = Counter()
    total = Fraction()
    for key,value in json.loads((HERE/"cover_weights.json").read_bytes()).items():
        i, weight = int(key), Fraction(value)
        if not (0<=i<len(cover) and weight>0):
            raise ValueError("invalid weight")
        for x in cover[i]:
            coeff[x]+=weight
        total+=weight
    if total!=Fraction(63,4) or coeff!={x:1 for x in range(1,64)}:
        raise ValueError("wrong dual")
    # Probes document the counter interface for just two fixed assignments.
    if not propagate(rows[:-308],27) or propagate(rows[:-308],28):
        raise ValueError("unexpected propagation")
    return total


if __name__=="__main__":
    print(verify(Path(sys.argv[1])))
