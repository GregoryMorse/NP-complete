"""Check the exact signed incidence interpretation of a selected block family."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import subprocess
import tempfile

from np.benchmarks.atlas06.cases import cases
from np.benchmarks.blind25.data import WORK, cnf
from np.native_sat.build import sha
from np.native_sat.rewrite.run import BINARY


def identify(rows, blocks):
    """Match every clause to one of five templates. No extra clauses allowed."""
    m, r = len(blocks), len(blocks[0])
    if len({abs(l) for b in blocks for l in b}) != m*r or not all(len(b)==r for b in blocks):
        raise ValueError("invalid blocks")
    actual = Counter(frozenset(c) for c in rows)
    # P is a column of a length-m choice row. The first signed
    # coordinate of each block is a candidate negated activity flag.
    p, q = [], []
    for pos in range(1, r):
        column = [b[pos] for b in blocks]
        if frozenset(column) in actual:
            p.append(pos)
        elif frozenset(-x for x in column) in actual:
            p.append(-pos)
        else:
            q.append(pos)
    def lit(b, h):
        return b[h] if h>0 else -b[-h]
    expected = []
    for h in p:
        expected.append([lit(b,h) for b in blocks])
    for b in blocks:
        expected.append([b[0]]+[b[h] for h in q])
        expected.extend([[-lit(b,h), -b[0]] for h in p])
        expected.extend([[-lit(b,h), -lit(b,j)] for h,j in combinations(p,2)])
    for a,b in combinations(blocks,2):
        expected.extend([[a[0], b[0], -a[h], -b[h]] for h in q])
    if not p or not q or actual != Counter(frozenset(c) for c in expected):
        raise ValueError("unsupported clause multiset")
    return dict(blocks=m, width=r, choices=p, colours=q, clauses=len(expected))


def run():
    case = next(c for c in cases() if c["family"] == "relativized-pigeon-hole")
    src = cnf(case["gbd"])
    if sha(src) != case["sha256"]:
        raise ValueError("input changed")
    with tempfile.TemporaryDirectory(dir=WORK) as tmp:
        root = Path(tmp)/"candidate"
        subprocess.run([BINARY, "chain", "lrat", src, root], check=True, timeout=30)
        blocks = [list(map(int, row.split()[:-1])) for row in (root/"blocks").read_text().splitlines()]
        lines = [line.split() for line in src.read_text().splitlines() if line and line[0] not in "cp"]
        if not all(c[-1]=="0" for c in lines):
            raise ValueError("expected one clause per line")
        return dict(gbd=case["gbd"], blocks_sha256=sha(root/"blocks"),
                    **identify([[int(l) for l in c[:-1]] for c in lines], blocks))


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
