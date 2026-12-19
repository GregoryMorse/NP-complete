"""Audit a relaxation of the two retired planning instances, offline."""
from collections import Counter
import hashlib
from itertools import combinations
import json
from pathlib import Path
import subprocess

from ..atlas21.normalize import quotient, unit_reduce
from .decoder import apply, compose, pieces, require, transitions

LOCK = Path(__file__).parent.parent / "atlas20/panel/inputs.json"


def orient(part, tail):
    # Choose the zero orientation of each slot by transport under the
    # suffix subgroup. A home piece has zero orientation at its own slot.
    q, moves = part["q"], part["actions"]
    n = 24 // q
    off, orbits = {}, []
    for slot in range(n):
        if slot in off:
            continue
        off[slot] = 0
        orbit = [slot]
        for j in orbit:
            for m in tail:
                k, d = divmod(moves[m][q*j + off[j]], q)
                if k not in off:
                    orbit.append(k)
                require(off.setdefault(k, d) == d, "suffix changes orientation")
        orbits.append(sorted(orbit))
    orbits.sort(key=len, reverse=True)
    require(list(map(len, orbits)) == ([8, 4] if q == 2 else [8]), "suffix orbits")
    index = {x:i for i,x in enumerate(sum(orbits, []))}

    def digit(x, i):
        j, r = divmod(x, q)
        return index[j]*q + (r + off[i] - off[j]) % q

    init = [None]*n
    for i, x in enumerate(part["initial"]):
        init[index[i]] = digit(x, i)
    acts = []
    for move in moves:
        a = [None]*24
        for i in range(n):
            for r in range(q):
                x = q*i+r
                a[index[i]*q+r] = digit(move[x], i)
        for i in range(n):
            for x in range(24):
                require(a[digit(x,i)] == digit(move[x],i), "frame transport")
        acts.append(a)
    for m in tail:
        require(all(acts[m][i]%q == i%q and (q == 3 or (i<16)==(acts[m][i]<16))
                    for i in range(24)), "unsafe suffix projection")
    return dict(q=q, initial=init, actions=acts)


def sign(digits):
    return sum(x > y for x,y in combinations(digits,2)) % 2


def run_plan(coords, cut, face, inverse, tail):
    data = [x for part in coords for p in part["actions"] for x in p]
    data += sum((p["initial"] for p in coords), [])
    data += [cut, *face, *inverse, *tail]
    run = subprocess.run(["./plan"], input=" ".join(map(str,data)), text=True,
                         capture_output=True, check=True, timeout=120)
    return json.loads(run.stdout)


def pair_audit(raw, allowed):
    # Each pair may use its own sequence. A negative result for even
    # one pair would already disprove a common plan.
    counts = [0]*18
    passed = 0
    pieces = [(p,i) for p in raw for i in range(len(p["initial"]))]
    for (a,i),(b,j) in combinations(pieces,2):
        initial = a["initial"][i], b["initial"][j]
        goal = a["q"]*i, b["q"]*j
        pairs = {initial}
        for t, moves in enumerate(allowed, 1):
            pairs = {(a["actions"][m][x],b["actions"][m][y]) for x,y in pairs for m in moves}
            if t==17 and goal in pairs:
                passed += 1
            if len(a["legal"][t][i])<24 or len(b["legal"][t][j])<24:
                pairs = {(x,y) for x,y in pairs if x in a["legal"][t][i] and y in b["legal"][t][j]}
            counts[t] += len(pairs)
    return dict(passed=passed, states=counts[1:])


def consecutive(perms,names,binary):
    counts = []
    for left,right in zip(names,names[1:]):
        pairs = set()
        for i,(a,_) in enumerate(left):
            for j,(b,_) in enumerate(right):
                if frozenset((-a,-b)) not in binary:
                    continue
                require(compose(perms[i],perms[j])==compose(perms[j],perms[i]), "unexpected order rule")
                pairs.add((a,b))
        require(all(frozenset((-a,-b)) in binary for (a,_),(b,_) in zip(left,right)),
                "missing repeated-face rule")
        counts.append(len(pairs))
    return counts


def eo_widths(a):
    rows = quotient(unit_reduce(a)[1])[1]
    binary = {frozenset(c) for c in rows if len(c)==2}
    return dict(sorted(Counter(len(c) for c in rows if len(c)>=3 and
                        all(frozenset((-x,-y)) in binary for x,y in combinations(c,2))).items()))


def audit(a):
    perms, names, allowed, pins, frames, side, centers, fixed, binary = transitions(a)
    groups, raw = pieces(perms, names, pins)
    tail = allowed[-1]
    cut = next(i for i,row in enumerate(allowed) if row == tail)
    require(allowed[cut:] == [tail]*(17-cut) and 10 <= cut <= 11 and len(tail)==10,
            "phase shape")
    coords = [orient(part,tail) for part in raw]
    face = [x for x,y in names[0]]
    face = [sorted(set(face)).index(x) for x in face]
    identity = tuple((i,0) for i in range(144))
    inverse = []
    for i,p in enumerate(perms):
        inverse.append(next(j for j,r in enumerate(perms) if compose(p,r)==identity))
    for pool in (list(range(18)),tail):
        for i in pool:
            require(inverse[i] in pool, "irreversible")
            for j in pool:
                if face[i] == face[j]:
                    r = compose(perms[i],perms[j])
                    require(r == identity or any(face[x] == face[i] and perms[x] == r
                                                 for x in pool), "face closure")
    parity = []
    for part in coords:
        q, init, acts = part["q"],part["initial"],part["actions"]
        parity.append(sign(init))
        require(sum(init)%q == 0, "illegal orientation sum")
        for i,p in enumerate(acts):
            require(sorted(p)==list(range(24)) and sum(p[::q])%q == 0, "bad turn")
            require(all(acts[inverse[i]][p[x]]==x for x in range(24)), "bad inverse")
    require(all(sign(a[::2])==sign(b[::3]) for a,b in
                zip(coords[0]["actions"],coords[1]["actions"])), "unpaired parity")
    result = run_plan(coords,cut,face,inverse,tail)
    walk = result["walk"]
    require(0 < result["prefix_length"] <= cut and
            len(walk) == result["prefix_length"] + 17-cut + result["extra"] and
            all(m in tail for m in walk[result["prefix_length"]:]), "suffix witness")
    state = tuple(pins[0][j] for j in range(144))
    for m in walk:
        state = apply(state,perms[m])
    require(state==tuple(pins[-1][j] for j in range(144)), "no valid full-state walk")
    return dict(cut=cut, parity=parity, analysis=result,
                moves=list(map(len,allowed)), pins=list(map(len,pins)),
                normalized=eo_widths(a), adjacent=consecutive(perms,names,binary),
                pair_projection=pair_audit(raw,allowed), restricted=tail, coordinates=coords)


def main():
    out = []
    for item in json.loads(LOCK.read_bytes())["instances"]:
        if item["family"] != "rubikcube":
            continue
        src = (Path("cases") / (item["gbd"]+".cnf")).read_bytes()
        require(hashlib.sha256(src).hexdigest()==item["sha256"], "input mismatch")
        a = [tuple(map(int,line.split()[:-1])) for line in src.splitlines()
             if line[:1] not in (b"p", b"c") and line.strip()]
        require(len(a)==item["m"], "clause count")
        rec = audit(a)
        print(item["gbd"][:8], rec["analysis"], flush=True)
        out.append(dict(gbd=item["gbd"],sha256=item["sha256"],**rec))
    require(len(out)==2, "wrong case set")
    Path("study.json").write_text(json.dumps(out, indent=2)+"\n")


if __name__=="__main__":
    main()
