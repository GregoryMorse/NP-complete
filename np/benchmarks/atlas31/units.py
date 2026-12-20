"""Lift small exact projections to a checked RUP prefix over an unmodified CNF."""
from hashlib import sha256
from io import StringIO
import json
import lzma
import sys
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
from time import perf_counter

from np.native_sat import bucket
from np.native_sat.bench import checker, verify_lrat
from np.native_sat.build import sha
from np.benchmarks.atlas25.strict import rup
from .cases import cases, verified

BIN = Path("pocket-units").resolve()


class Prefix:
    """Check each ordered hint locally as well as in the final external replay."""
    def __init__(self,m):
        self.m = m
        self.original = {}
        self.steps = []
        self.ids = {}
        self.db = [None]

    def put(self,key,row):
        if key in self.ids:
            raise ValueError("ID reused")
        self.ids[key] = len(self.db)
        self.db.append(row)

    def use(self,id):
        if id not in self.ids:
            self.put(id,self.original[id])
        return id

    def add(self,row,hints):
        rup(row,[self.ids[h] for h in hints],self.db)
        id = self.m+len(self.steps)+1
        self.put(id,row)
        self.steps.append((id,row,hints))
        return id

    def text(self,shift=0):
        out = StringIO()
        for id,row,hints in self.steps:
            print(id+shift,*row,0,*(h+shift if h>self.m else h for h in hints),0,file=out)
        return out.getvalue()


def extract(src,residual=False):
    lines = subprocess.check_output([BIN,src,*(["residual"] if residual else [])],text=True).splitlines()
    units = [[],[],[]]
    targets, premises, reasons = {},{},{}
    for line in lines:
        tag, *nums = line.split()
        i,*data = map(int,nums)
        if tag=="unit":
            first,second,local,full,*inside = data
            target = tuple(sorted((first,second))) if second else (first,)
            units[i].append([first,second,local,full])
            if inside:
                targets[target] = inside
        elif tag=="premise":
            premises[i] = data
        elif tag=="reason":
            reasons[i] = data
        else:
            raise ValueError(tag)
    return units,targets,premises,reasons


def root_reasons(reasons):
    # Rebuild root closure from original clauses alone. No guessed unit.
    known = {}
    while True:
        before = len(known)
        for id,row in reasons.items():
            free = {x for x in row if -x not in known}
            if not free:
                raise ValueError("root conflict")
            if len(free)==1:
                known.setdefault(free.pop(),id)
        if len(known)==before:
            return known


def compile_units(m,targets,premises,reasons):
    prefix = Prefix(m)
    prefix.original = {**premises,**reasons}
    forced = root_reasons(reasons)
    done = {}

    def root(x):
        if x not in done:
            src = prefix.use(forced[x])
            deps = [root(-l) for l in reasons[src] if l!=x]
            done[x] = prefix.add([x],deps+[src]) if deps else src
        return done[x]

    goals = []
    for t,inside in targets.items():
        variables = set(inside)
        ids,rows = [],[]
        for id,c in premises.items():
            if not any(abs(x) in variables for x in c) or any(-l in c for l in t):
                continue
            if any(x in forced for x in c):
                raise ValueError("satisfied premise")
            hints = [root(-x) for x in c if -x in forced]
            reduced = [x for x in c if -x not in forced]
            source = prefix.use(id)
            ids.append(prefix.add(reduced,hints+[source]) if hints else source)
            rows.append([x for x in reduced if x not in t])

        # Refute the restriction t=false. Every local addition C lifts to
        # (t or C) because falsifying it restores exactly that restriction.
        names = [0]+inside+sorted({abs(l) for c in rows for l in c}-variables)
        mapping = {v:i for i,v in enumerate(names)}
        local = [[mapping[abs(l)]*(1 if l>0 else -1) for l in c] for c in rows]
        proof = StringIO()
        if bucket.solve(len(names)-1,local,range(1,len(names)),proof=proof) is not None:
            raise ValueError("projection witness not forced")
        for line in proof.getvalue().splitlines():
            id,*data = map(int,line.split())
            cut = data.index(0)
            if id!=len(ids)+1 or data[-1]!=0:
                raise ValueError("bad local proof")
            clause = list(t)+[names[abs(l)]*(1 if l>0 else -1) for l in data[:cut]]
            ids.append(prefix.add(clause,[ids[h-1] for h in data[cut+1:-1]]))
        if prefix.db[prefix.ids[ids[-1]]]!=list(t):
            raise ValueError("wrong conclusion")
        goals.append(ids[-1])
    return sliced(prefix,goals)


def sliced(prefix,goals):
    # Recheck the ancestor slice independently with contiguous IDs.
    keep = set(goals)
    for i,_,hints in reversed(prefix.steps):
        if i in keep:
            keep.update(hints)
    compact = Prefix(prefix.m)
    compact.original = prefix.original
    ids = {i:compact.use(i) for i in keep if i<=prefix.m}
    for i,c,hints in prefix.steps:
        if i in keep:
            ids[i] = compact.add(c,[ids[h] for h in hints])
    return compact,[ids[i] for i in goals]


def replay(src,prefix,goals,targets):
    # The query assumes at least one conclusion is false. For all-unit
    # targets this takes just one clause. Otherwise use selectors z_i,
    # an ALO and the implications z_i => not l for every l in target i.
    # No query clause may occur in the prefix's hints.
    with TemporaryDirectory(dir=".") as name:
        extended = Path(name)/"query.cnf"
        proof = Path(name)/"query.lrat"
        m = prefix.m
        simple = all(len(c)==1 for c in targets)
        with src.open("rb") as f,extended.open("wb") as out:
            p,kind,n,count = f.readline().split()
            if (p,kind,int(count))!=(b"p",b"cnf",m):
                raise ValueError("unexpected header")
            n = int(n)
            query,links = [],[]
            if simple:
                query.append([-c[0] for c in targets])
            else:
                query.append(list(range(n+1,n+1+len(targets))))
                for i,c in enumerate(targets,1):
                    links.append([])
                    for x in c:
                        query.append([-(n+i),-x])
                        links[-1].append(m+len(query))
                n+=len(targets)
            count = len(query)
            out.write(f"p cnf {n} {m+count}\n".encode())
            shutil.copyfileobj(f,out)
            for c in query:
                out.write(("\n"+" ".join(map(str,c))+" 0\n").encode())
        with proof.open("w",encoding="ascii",newline="\n") as out:
            out.write(prefix.text(count))
            last = m+count+len(prefix.steps)
            end = []
            for i,h in enumerate(goals):
                if simple:
                    end.append(h+count)
                else:
                    last+=1
                    print(last,-query[0][i],0,*links[i],h+count,0,file=out)
                    end.append(last)
            print(last+1,0,*end,m+1,0,file=out)
        start = perf_counter()
        verify_lrat(extended,proof)
        return dict(check_seconds=perf_counter()-start,query_sha256=sha(extended),
                    proof_sha256=sha(proof),checker=sha(checker(True)))


def measure(src,m,folder,key,residual=False):
    units,targets,premises,reasons = extract(src,residual)
    out = dict(input=sha(src),binary=sha(BIN),units=units,targets=list(targets))
    if not targets:
        return out
    prefix,goals = compile_units(m,targets,premises,reasons)
    checked = replay(src,prefix,goals,targets)
    text = prefix.text()
    out.update(goals=goals,steps=len(prefix.steps),sources=len(prefix.ids)-len(prefix.steps),
               prefix_bytes=len(text),prefix_sha256=sha256(text.encode()).hexdigest(),**checked)
    # Retain exactly the original premises used, for small offline checks.
    used = {i:prefix.original[i] for i in sorted(prefix.ids) if i<=m}
    witnesses = json.dumps(used,separators=(",",":")).encode()
    out.update(clauses=m,slice_sha256=sha256(witnesses).hexdigest())
    (folder/(key+".lrat.xz")).write_bytes(lzma.compress(text.encode()))
    (folder/(key+".rows.xz")).write_bytes(lzma.compress(witnesses))
    return out


def main(folder):
    from .after import CADICAL,FLAGS
    from .cases import HERE
    record = json.loads((HERE/"after.json").read_bytes())
    if record["cadical"]!=sha(CADICAL) or record["flags"]!=FLAGS:
        raise ValueError("wrong preprocessor")
    row, = [r for r in cases() if r["family"]=="baseball-lineup"]
    folder.mkdir()
    raw = measure(verified(row),row["m"],folder,row["gbd"][:8])
    residuals = {}
    for trial in record["trials"]:
        # Every other case has no units and every new binary was
        # already RUP on one of the local regions which supplied it.
        if not (trial["up"]["beyond_local_bins"] or trial["up"]["distinct_units"]):
            continue
        row, = [x for x in cases() if x["gbd"]==trial["gbd"]]
        with TemporaryDirectory(dir=".") as name:
            target = Path(name)/"simplified.cnf"
            subprocess.run([CADICAL,*FLAGS,"-o",target,verified(row)],
                           check=True,capture_output=True,timeout=210)
            if sha(target)!=trial["sha256"]:
                raise ValueError("residual drift")
            with target.open("rb") as f:
                m = int(f.readline().split()[3])
            residuals[row["gbd"]] = measure(target,m,folder,row["gbd"][:8],True)
    return dict(raw=raw,residuals=residuals)


if __name__=="__main__":
    print(json.dumps(main(Path(sys.argv[1])),indent=2))
