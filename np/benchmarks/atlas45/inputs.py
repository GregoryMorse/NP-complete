"""Retrospective targets from the existing 120-input lock."""
from concurrent.futures import ThreadPoolExecutor
from np.benchmarks.atlas44.inputs import cases, fetch

UNSAT = [i for i,c in enumerate(cases) if c["known"]=="UNSAT"]
CIRCUITS = [18,34,48,68,0]
MULTIPLIERS = [1,111]
assert len(UNSAT)==57 and set(CIRCUITS + MULTIPLIERS)<=set(UNSAT)


if __name__=="__main__":
    import sys
    shard = int(sys.argv[1])
    ids = list(dict.fromkeys((CIRCUITS+MULTIPLIERS if shard else [])+UNSAT[shard::2]))
    with ThreadPoolExecutor(3) as pool:
        for i,_ in zip(ids,pool.map(fetch,ids),strict=True):
            print(i,flush=True)
