"""Inspect exact RR129 cell-pair exclusions and the projected matching relaxation."""
from collections import Counter
import hashlib
from pathlib import Path
import argparse
import json
import time

from np.preprocessing import double_matching


def rows(lines):
    current = []
    for line in lines:
        words = line.split()
        if not words or words[0] in (b"p",b"c"):
            continue
        if words[0]==b"%":
            break
        for word in words:
            value = int(word)
            if value:
                current.append(value)
            else:
                yield tuple(current)
                current.clear()
    if current:
        raise ValueError("incomplete clause")


def perfect(domains):
    """Match rows to distinct columns using augmenting paths on integer masks."""
    order = sorted(range(len(domains)),key=lambda i:domains[i].bit_count())
    mate = [-1]*len(order)
    def augment(i):
        nonlocal seen
        choices = domains[i] & ~seen
        while choices:
            bit = choices & -choices
            col = bit.bit_length()-1
            seen |= bit
            if mate[col]<0 or augment(mate[col]):
                mate[col] = i
                return True
            choices &= ~seen
        return False

    free = (1<<len(mate))-1
    for i in order:
        options = domains[i] & free
        if options:
            bit = options & -options
            mate[bit.bit_length()-1] = i
            free ^= bit
        else:
            seen = 0
            if not augment(i):
                return False
            free = sum(1<<j for j,x in enumerate(mate) if x<0)
    return True


def analyze(graph):
    k = len(graph.cells)
    pairs = [tuple(abs(x) for x in cell) for row in graph.cells for cell in row]
    stride = (len(graph.inactive)+8)//8
    conflicts = graph.conflicts
    def bit(x,y):
        if x>y:
            x,y = y,x
        return (conflicts[x*stride+(y>>3)] >> (y&7)) & 1
    # Lists of column masks per forced cell. No Python object per binary clause.
    domains = [[0]*k for _ in pairs]
    tiles,identity,patterns = Counter(),Counter(),Counter()
    for u,(a,b) in enumerate(pairs):
        i,p = divmod(u,k)
        domains[u][i] = 1<<p
        for v in range((i+1)*k,len(pairs)):
            j,q = divmod(v,k)
            if p==q:
                continue
            c,d = pairs[v]
            pattern = bit(a,c)+2*bit(a,d)+4*bit(b,c)+8*bit(b,d)
            count = pattern.bit_count()
            patterns[pattern] += 1
            tiles[count] += 1
            if p==i and q==j:
                identity[count] += 1
            if count!=4:
                domains[u][j] |= 1<<q
                domains[v][i] |= 1<<p
    failed = sum(not perfect(row) for row in domains)
    return dict(order=k,disjoint_cell_pairs=sum(tiles.values()),
                exclusions_per_pair=dict(sorted(tiles.items())),
                four_bit_patterns=dict(sorted(patterns.items())),
                first_matching=dict(sorted(identity.items())),
                first_matching_exclusions=sum(c*n for c,n in identity.items()),
                tested_cells=len(pairs),failed_matching=failed)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cnf",type=Path)
    opt = parser.parse_args()
    start = time.perf_counter()
    with opt.cnf.open("rb") as f:
        digest = hashlib.file_digest(f,"sha256").hexdigest()
    if digest!="7f0930ded4fc4d1e1d93825b075117ae09b81074baaa785f67640d0b4958840e":
        raise ValueError("expected the locked CFI input")
    with opt.cnf.open("rb") as f:
        graph = double_matching.recover(8192,rows(f))
    if graph is None:
        raise ValueError("guard failed")
    report = analyze(graph)
    report.update(input_sha256=digest,seconds=round(time.perf_counter()-start,6),
                  implementation=hashlib.sha256(Path(double_matching.__file__).read_bytes()).hexdigest(),
                  script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    print(json.dumps(report,indent=2))


if __name__=="__main__":
    main()
