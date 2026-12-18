"""Count supports and forbidden tuples on the retired panel, without solving."""
from collections import Counter, defaultdict
import json
import sys
from pathlib import Path
from np.benchmarks.blind25.data import cnf
from np.native_sat.build import sha

PANEL = Path(__file__).resolve().parents[1]/"atlas08"
PARITY = {"binary-tree-parity","linear-equations","or_randxor","xor-shifting","equivalence-chain-principle"}


def profile(path):
    counts, occ, groups = Counter(), Counter(), defaultdict(set)
    with path.open() as src:
        for line in src:
            if line.startswith(("p","c")):
                continue
            *row,end = map(int,line.split())
            if end or 0 in row:
                raise ValueError("expected one clause per line")
            counts[len(row)] += 1
            row.sort(key=abs)
            key = tuple(map(abs,row))
            occ.update(key)
            groups[key].add(sum(1<<i for i,x in enumerate(row) if x<0))
    sets = Counter((len(k),len(v)) for k,v in groups.items())
    linear = Counter(len(k) for k,v in groups.items() if k and len(v)==1<<(len(k)-1) and
                     len({m.bit_count()%2 for m in v})==1)
    return dict(widths=counts, tables={f"{k}/{l}":n for (k,l),n in sorted(sets.items())},
                linear=linear, degrees=occ.most_common(1)[0][1], degree_hist=Counter(occ.values()).most_common(8))


if __name__=="__main__":
    profiles = {}
    for c in json.loads((PANEL/f"inputs{int(sys.argv[1])}.json").read_bytes())["instances"]:
        if c["family"] in PARITY | {"graph-coloring"}:
            src = cnf(c["gbd"])
            if sha(src)!=c["sha256"]:
                raise ValueError("input changed")
            profiles[c["family"]] = profile(src)
    print(json.dumps(profiles,indent=2))
