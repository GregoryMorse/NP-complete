"""Two setup classes with a one-slot changeover and unavailable starts."""
from itertools import combinations, permutations
from random import Random


def instance(m,unavailable,seed=0):
    # Four unit jobs, two in each setup class. The position ordering
    # inside a demand is semantic. Row order and variable labels are not.
    rng=Random(seed)
    ids=[u*rng.choice((-1,1)) for u in range(1,4*m+1)]
    rng.shuffle(ids)
    jobs=[ids[i*m:(i+1)*m] for i in range(4)]
    rows=jobs.copy()
    for t in range(m):
        for a,b in combinations(jobs,2):
            rows.append([-a[t],-b[t]])
        if unavailable>>t&1:
            rows.extend([-job[t]] for job in jobs)
        if t:
            for a,b in permutations(range(4),2):
                if a//2!=b//2:
                    rows.append([-jobs[a][t-1],-jobs[b][t]])
    rng.shuffle(rows)
    return rows


def possible(m,unavailable):
    for times in permutations([t for t in range(m) if not unavailable>>t&1],4):
        if all(abs(times[a]-times[b])>=2 for a in range(2) for b in range(2,4)):
            return True
    return False
