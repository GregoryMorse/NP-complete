"""Identify the retired slices from study 43 and verify archived CNF bytes."""
from concurrent.futures import ThreadPoolExecutor
from np.benchmarks.atlas43.report import ARMS, GROUPS, load, profile

cases, rows = load()
cases = profile(cases, rows)
VERIFY = [i for i,c in enumerate(cases) if c["family"] in GROUPS["Verification and equivalence"]
          and (c["any"] or all(rows[i,a]["status"]=="TIMEOUT" for a in ARMS))]
SWINGS = [i for i,c in enumerate(cases) if c["known"]=="SAT" and 0<len(c["wins"])<3]
PHP, = [i for i,c in enumerate(cases) if c["family"]=="pigeon-hole"]
assert len(VERIFY)==len(SWINGS)==15 and sum(cases[i]["any"] for i in VERIFY)==4


def fetch(i):
    from np.benchmarks.atlas08.panel import get
    c=cases[i]
    r=get({"gbd":c["gbd"]})
    if not r.items()<=c.items():
        raise ValueError(f"input drift on {i}")


if __name__=="__main__":
    import sys
    with ThreadPoolExecutor(3) as pool:
        list(pool.map(fetch, SWINGS + (VERIFY+[PHP] if "--census" in sys.argv else [])))
