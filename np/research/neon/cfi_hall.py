"""Hall support and a replayable certificate for a guarded double-edge quotient."""
from collections import Counter
import argparse
import hashlib
import json
from pathlib import Path
import time

from np.preprocessing import double_matching
from np.research.neon.cfi_cells import rows
from np.research.neon.cfi_support import bits

DIGEST = "7f0930ded4fc4d1e1d93825b075117ae09b81074baaa785f67640d0b4958840e"


def quotient(graph):
    """Check all four original bits for every pair. Return support by row."""
    k = len(graph.cells)
    cells = [tuple(abs(x) for x in cell) for row in graph.cells for cell in row]
    stride = (len(graph.inactive)+8)//8
    conflicts = graph.conflicts
    def forbidden(x,y):
        if x>y:
            x,y = y,x
        return (conflicts[x*stride+(y>>3)] >> (y&7)) & 1
    support = [[0]*k for _ in cells]
    for u,(a,b) in enumerate(cells):
        i,p = divmod(u,k)
        if forbidden(a,b) or forbidden(a,a) or forbidden(b,b):
            raise ValueError("non-free internal choices")
        support[u][i] = 1<<p
        for v in range(u+1,len(cells)):
            j,q = divmod(v,k)
            c,d = cells[v]
            n = forbidden(a,c)+forbidden(a,d)+forbidden(b,c)+forbidden(b,d)
            if n==4:
                continue
            if n or i==j or p==q:
                raise ValueError("nonuniform block or missing assignment exclusion")
            support[u][j] |= 1<<q
            support[v][i] |= 1<<p
    return support


def deficit(adj):
    """Return a Hall-deficient row bitset or zero if a perfect matching exists."""
    k = len(adj)
    mate = [-1]*k
    def augment(i):
        nonlocal seen
        choices = adj[i] & ~seen
        while choices:
            bit = choices & -choices
            col = bit.bit_length()-1
            seen |= bit
            if mate[col]<0 or augment(mate[col]):
                mate[col] = i
                return True
            choices &= ~seen
        return False

    free = (1<<k)-1
    for i in sorted(range(k),key=lambda j:adj[j].bit_count()):
        options = adj[i] & free
        if options:
            bit = options & -options
            mate[bit.bit_length()-1] = i
            free ^= bit
        else:
            seen = 0
            if not augment(i):
                return (1<<i) | sum(1<<mate[j] for j in bits(seen))
            free = sum(1<<j for j,x in enumerate(mate) if x<0)
    return 0


def restrict(live,support,u):
    return [a&b for a,b in zip(live,support[u])]


def state(live):
    return dict(cells=sum(r.bit_count() for r in live),
                row_widths=dict(sorted(Counter(r.bit_count() for r in live).items())),
                column_widths=dict(sorted(Counter(sum((r>>j)&1 for r in live)
                                                   for j in range(len(live))).items())))


def close(support):
    k = len(support[0])
    live = [(1<<k)-1]*k
    history = []
    while True:
        bad = deficit(live)
        step = dict(**state(live),deficit=bad,remove=[])
        history.append(step)
        if bad:
            break
        for i,row in enumerate(live):
            for col in bits(row):
                u = i*k+col
                witness = deficit(restrict(live,support,u))
                if witness:
                    step["remove"].append([u,witness])
        if not step["remove"]:
            break
        for u,w in step["remove"]:
            live[u//k] ^= 1<<(u%k)
    return history,live


def verify(support,history):
    """Replay soundness using set unions only, independently of augment()."""
    k = len(support[0])
    live = [(1<<k)-1]*k
    def check(adj,w):
        if not 0<w<(1<<k):
            raise ValueError("invalid row set")
        neighbors = 0
        for i in bits(w):
            neighbors |= adj[i]
        if neighbors.bit_count()>=w.bit_count():
            raise ValueError("not a Hall deficit")
    if not history:
        raise ValueError("missing rounds")
    for idx,step in enumerate(history):
        if step["cells"]!=sum(x.bit_count() for x in live):
            raise ValueError("bad active set size")
        if step["deficit"]:
            check(live,step["deficit"])
        if bool(step["deficit"] or not step["remove"])!=(idx==len(history)-1):
            raise ValueError("bad stop")
        if step["deficit"] and step["remove"]:
            raise ValueError("unexpected terminal removals")
        dead = [0]*k
        for u,w in step["remove"]:
            if not 0<=u<k*k:
                raise ValueError("invalid cell")
            i,j = divmod(u,k)
            if (not live[i] & (1<<j)) or dead[i] & (1<<j):
                raise ValueError("absent or duplicate cell")
            check([live[t]&support[u][t] for t in range(k)],w)
            dead[i] |= 1<<j
        live = [a & ~b for a,b in zip(live,dead)]
    return live


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cnf",type=Path)
    parser.add_argument("--verify",type=Path)
    args = parser.parse_args()
    start = time.perf_counter()
    with args.cnf.open("rb") as f:
        if hashlib.file_digest(f,"sha256").hexdigest()!=DIGEST:
            raise ValueError("wrong input")
    with args.cnf.open("rb") as f:
        graph = double_matching.recover(8192,rows(f))
    if not graph:
        raise ValueError("guard failed")
    support = quotient(graph)
    if args.verify:
        data = json.loads(args.verify.read_bytes())
        if data["input_sha256"]!=DIGEST or verify(support,data["rounds"])!=data["live"]:
            raise ValueError("invalid record")
        print("verified Hall certificate on original input")
        return
    history,live = close(support)
    if verify(support,history)!=live:
        raise ValueError("certificate mismatch")
    print(json.dumps(dict(input_sha256=DIGEST,live=live,rounds=history,
                          seconds=round(time.perf_counter()-start,6),
                          script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()),
                     separators=(",",":")))


if __name__=="__main__":
    main()
