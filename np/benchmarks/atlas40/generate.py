"""Frozen independent-set graph generator and separate bitmask optimum oracle."""
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
from random import Random

from np.benchmarks.atlas36.audit import machine

FAMILIES = ("binomial", "cubic-cycle", "geometric", "torus", "line",
            "blocks", "wheels", "bridged-cliques")


def graph(family, rep):
    """Vertex indices here are zero based. DIMACS inputs start at one."""
    seed = 340000 + 10*FAMILIES.index(family) + rep
    rng = Random(seed)
    n = 32 + 4*rep
    edges = set()

    def add(i, j):
        if i == j:
            raise ValueError("loop")
        edges.add((min(i,j), max(i,j)))

    def cycle(start, size):
        for i in range(size):
            add(start+i, start+(i+1)%size)

    if family == "binomial":
        for i,j in combinations(range(n), 2):
            if rng.randrange(100) < 21+7*rep:
                add(i,j)
    elif family == "cubic-cycle":
        cycle(0, n)
        order = list(range(n))
        for _ in range(1000):
            rng.shuffle(order)
            pairs = list(zip(order[::2], order[1::2]))
            if all(tuple(sorted(p)) not in edges for p in pairs):
                for i,j in pairs:
                    add(i,j)
                break
        else:
            raise ValueError("matching generation failed")
    elif family == "geometric":
        xy = [(rng.randrange(1000), rng.randrange(1000)) for _ in range(n)]
        for i,j in combinations(range(n), 2):
            if sum((a-b)**2 for a,b in zip(xy[i], xy[j])) <= 320**2:
                add(i,j)
    elif family == "torus":
        h,w = ((5,5), (5,7), (5,9), (7,7))[rep]
        n = h*w
        for r in range(h):
            cycle(r*w, w)
            for i in range(w):
                add(r*w+i, ((r+1)%h)*w+i)
    elif family == "line":
        pairs = list(combinations(range(7+2*rep), 2))
        n = len(pairs)
        for i,j in combinations(range(n), 2):
            if set(pairs[i]).intersection(pairs[j]):
                add(i,j)
    elif family == "blocks":
        n = (4+rep)*16
        for start in range(0,n,16):
            for i,j in combinations(range(start, start+16), 2):
                if rng.randrange(100) < 36:
                    add(i,j)
    elif family == "wheels":
        n = 0
        for j in range(5+rep):
            m = 5+2*(j%3)
            cycle(n,m)
            for i in range(m):
                add(n+i,n+m)
            n += m+1
    elif family == "bridged-cliques":
        n = 0
        for j in range(9+rep):
            m = 3+rng.randrange(4)
            for i,k in combinations(range(n,n+m), 2):
                add(i,k)
            if j:
                add(n-1,n)
            n += m
    else:
        raise ValueError(family)
    return seed, n, sorted(edges)


def optimum(n, edges):
    """Exact deletion recurrence on each connected component. No coloring bound."""
    adj = [0]*n
    for i,j in edges:
        adj[i] |= 1<<j
        adj[j] |= 1<<i

    @lru_cache(maxsize=500000)
    def solve(s):
        if not s:
            return 0
        v = (s & -s).bit_length()-1
        comp = todo = 1<<v
        while todo:
            u = (todo & -todo).bit_length()-1
            todo ^= 1<<u
            more = adj[u] & s & ~comp
            comp |= more
            todo |= more
        if comp != s:
            return solve(comp) | solve(s ^ comp)
        rem = s ^ (1<<v)
        take = (1<<v) | solve(rem & ~adj[v])
        if (adj[v] & s).bit_count() <= 1:
            return take
        skip = solve(rem)
        return take if take.bit_count() >= skip.bit_count() else skip

    best = solve((1<<n)-1)
    solve.cache_clear()
    return [i+1 for i in range(n) if (best>>i)&1]


def cases():
    fingerprints = set()
    for family in FAMILIES:
        for rep in range(4):
            seed, n, edges = graph(family,rep)
            degrees = [0]*n
            for i,j in edges:
                degrees[i] += 1
                degrees[j] += 1
            signature = tuple(sorted(degrees))
            if signature in fingerprints or n in (256,512):
                raise ValueError("distinct graphs not certified")
            fingerprints.add(signature)
            best = optimum(n,edges)
            if any(i+1 in best and j+1 in best for i,j in edges):
                raise ValueError("not independent")
            for gap in (0,1):
                k = len(best)+gap
                rows = list(machine(n,k)) + [(-i-1,-j-1) for i,j in edges]
                size = n*(k+2)-k*(k-1)//2
                if not gap:
                    on = set(best)
                    start = n
                    for i in range(1,n+1):
                        on.add(start+1+sum(v<=i for v in best))
                        start += min(i,k)+1
                    if start != size or not all(any((abs(v) in on)==(v>0) for v in row)
                                                for row in rows):
                        raise ValueError("counter witness failed")
                # Independently rename and complement all variables and verify
                # the SAT witness after the final serialization.
                rng = Random(seed*2+gap)
                subst = [rng.choice((-i,i)) for i in range(1,size+1)]
                rng.shuffle(subst)
                renamed = [[subst[abs(v)-1]*(1 if v>0 else -1) for v in c] for c in rows]
                for c in renamed:
                    rng.shuffle(c)
                rng.shuffle(renamed)
                text = f"p cnf {size} {len(rows)}\n"+"".join(
                    " ".join(map(str,c))+" 0\n" for c in renamed)
                if not gap:
                    truth = {v if i in on else -v for i,v in enumerate(subst,1)}
                    if not all(any(int(v) in truth for v in line.split()[:-1])
                               for line in text.splitlines()[1:]):
                        raise ValueError("renamed witness failed")
                raw = text.encode("ascii")
                digest = sha256(raw).hexdigest()
                # gbd is the shared harness key. Synthetic IDs are local only.
                yield dict(gbd="local-"+digest[:32], sha256=digest, family=family,
                           seed=seed, vertices=n, edges=len(edges), best=best, k=k,
                           n=size, m=len(rows), result="unsat" if gap else "sat"), raw
