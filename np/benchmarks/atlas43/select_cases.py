"""Sample public competition entries across years with no family quotas."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

from np.benchmarks.atlas35 import select_cases as base

HERE = Path(__file__).resolve().parent
SOURCES = base.previous.DIGESTS
OMIT = frozenset("""
cryptography cryptography-simon cryptography-ascon cryptography-cbmc
minimum-disagreement-parity minimal-disagreement-parity syndrome-decoding
satcoin discrete-logarithm prime-factoring fermat md5-equivalence-checking
ecc-equivalence-checking xor-shifting polynomial-multiplication circuit-multiplier
prime-testing multiplier-circuits unknown
""".split())
VETO = re.compile(r"pkcs|s2n|cipher|sha[-_ ]?[1235]|satcoin|bitcoin|md5|aes|sbox|preimage|ascon|private.key", re.I)


def rank(r):
    return sha256(f"atlas36-pareto-v1/{r[0]}/{r[1]}".encode()).digest()


def select(paths):
    data = [(y,*r) for (y,d),path in zip(SOURCES.items(),paths,strict=True)
            for r in base.previous.panel.table(path,d)]
    locks = base.prior()+[base.HERE/"inputs0.json",base.HERE/"inputs1.json",
                          HERE.parent/"atlas38/inputs.json",HERE.parent/"atlas42/inputs42.json"]
    used = {c.get(k) for path in locks for c in json.loads(path.read_bytes())["instances"]
            for k in ("gbd","isohash")}
    pool = [r for r in data if r[3] not in OMIT and not VETO.search(r[-2])]
    sample, seen = [], set()
    for year,g,h,family,_,result,*_,names,track in sorted(pool,key=rank):
        if not (re.fullmatch("[a-f0-9]{32}",g) and re.fullmatch("[a-f0-9]{32}",h)):
            continue
        if g in seen or h in seen:
            continue
        if f"main_{year}" not in track or result not in ("sat","unsat","unknown"):
            raise ValueError(g)
        seen.update((g,h))
        sample.append(dict(year=year,gbd=g,isohash=h,family=family,result=result,
                           filename=names.split(",")[0],prior=g in used or h in used))
        if len(sample)==120:
            break
    return dict(sources={base.previous.SOURCE+str(k):v for k,v in SOURCES.items()},
                entries=len(data),eligible_entries=len(pool),
                exclusions=Counter(r[3] for r in data if r[3] in OMIT or VETO.search(r[-2])),
                prior_locks=[p.relative_to(HERE.parent).as_posix() for p in locks],instances=sample)


if __name__=="__main__":
    with (HERE/"selection.json").open("x",newline="\n") as f:
        print(json.dumps(select(list(map(Path,sys.argv[1:]))),indent=2),file=f)
