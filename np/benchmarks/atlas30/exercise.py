"""Small independent model/proof checks, boundary cases and planar grid series."""
import json
import random
import subprocess
from collections import Counter
from itertools import combinations, product
from pathlib import Path
from tempfile import TemporaryDirectory

from np.benchmarks.atlas25.strict import check
from np.native_sat import route
from np.native_sat.bench import verify_lrat, verify_model
from np.native_sat.separators import bags, nested


def truth(n, rows):
    return any(all(any(values[abs(x)-1] == (x>0) for x in c) for c in rows)
               for values in product((False,True), repeat=n))


def grid(s, defect):
    # Triangulated planar primal graph. Adjacent vertices have opposite bits.
    # Flip a corner edge to create an inconsistent cycle.
    rows = []
    for i in range(1,s*s+1):
        for d in (1,s):
            if i+d<=s*s and (d==s or i%s):
                j = -(i+d) if defect and i==d==1 else i+d
                rows.extend([(i,j),(-i,-j)])
        if i%s and i+s<=s*s:
            rows.append((i,i+1,i+s))
    return rows


def cubic_grid(s, defect):
    """Planar cubic graph with parity constraints over edges, all clauses width 3."""
    edges, vertices = {}, []

    def edge(a,b):
        return edges.setdefault(tuple(sorted((a,b))),len(edges)+1)

    for y in range(s):
        for x in range(s):
            v = y*s+x
            incident = [edge(v,yy*s+xx)
                        for xx,yy in ((x,y-1),(x+1,y),(x,y+1),(x-1,y))
                        if 0<=xx<s and 0<=yy<s]
            if len(incident)==2:
                # Close each pair of corners along the outer face.
                incident.append(edge(v,y*s+s-1-x))
            if len(incident)==4:
                # Split the vertex along two consecutive pairs of edges.
                link = edge(v,v)
                vertices.append((*incident[:2],link))
                incident = [*incident[2:],link]
            vertices.append(tuple(incident))
    rows = []
    for i,vertex in enumerate(vertices):
        charge = sum(v%2 for v in vertex)%2 ^ int(defect and i==0)
        for bits in product(range(2),repeat=3):
            if sum(bits)%2!=charge:
                rows.append(tuple(-v if b else v for b,v in zip(bits,vertex)))
    return len(edges),rows


def tiny():
    yield 0, []
    yield 0, [()]
    yield 4, [(1,2),(),(3,)]
    yield 4, [(1,1),(-1,-1)]
    yield 5, [(1,-1),(-1,-1,2),(-2,3),(4,)]
    yield 5, [(1,2),(-2,3),(-4,),(4,)]
    yield 3, [tuple(i if s else -i for i,s in enumerate(bits,1))
              for bits in product(range(2),repeat=3)]
    clauses = [(1,),(-1,),(2,),(-2,), (1,2),(1,-2),(-1,2),(-1,-2)]
    for mask in range(256):
        yield 2, [c for i,c in enumerate(clauses) if mask>>i & 1]
    rand = random.Random(30)
    for _ in range(180):
        n = rand.randint(1,8)
        rows = [tuple(rand.choice((-1,1))*rand.randint(1,n)
                      for _ in range(rand.randint(1,5))) for _ in range(rand.randint(1,5*n))]
        yield n, rows


def activation(k):
    def p(i,j): return i*k+j+1
    def g(j): return k*k+j+1
    def q(j,h): return k*k+k+j*(k-1)+h+1
    r = range(k)
    demands = [tuple(p(i,j) for j in r) for i in r]
    guards = [(-g(j), *(q(j,h) for h in range(k-1))) for j in r]
    links = [(-p(i,j),g(j)) for i in r for j in r]
    first = [(-p(i,j),-p(t,j)) for i,t in combinations(r,2) for j in r]
    second = [(-g(i),-g(t),-q(i,h),-q(t,h)) for i,t in combinations(r,2) for h in range(k-1)]
    return 2*k*k, demands+guards+links+first+second


def slots(b):
    # Add an isolated two-row disequality outside the overfull clique.
    k = 1<<b
    pairs = [(k+1,k+2), *combinations(range(k+1),2)]
    return b*(k+3), [tuple((i*b+t+1)*(-1 if v>>t & 1 else 1)
                           for i in pair for t in range(b)) for pair in pairs for v in range(k)]


def shuffled(n,rows,seed):
    rand = random.Random(seed)
    perm = list(range(1,n+1))
    rand.shuffle(perm)
    mapping = [0]+[v*rand.choice((-1,1)) for v in perm]
    out = [[mapping[abs(x)]*(1 if x>0 else -1) for x in c] for c in rows]
    for c in out:
        rand.shuffle(c)
    rand.shuffle(out)
    return out


def measure(base):
    src, dst, order_path = [base/name for name in ("in.cnf","out.lrat","order")]
    summary = Counter()
    grid_runs, controls = [], []

    def run(n,rows,args,expected,order=None):
        data = (f"p cnf {n} {len(rows)}\n"+"".join(
            "".join(f"{x} " for x in c)+"0\n" for c in rows)).encode()
        src.write_bytes(data)
        dst.unlink(missing_ok=True)
        if order is not None:
            order_path.write_text(" ".join(map(str,order))+"\n",encoding="ascii")
            args = [*args,"--order="+str(order_path)]
        result = subprocess.run([route.FRONT,"--lrat",*args,src,dst],
                                capture_output=True,text=True,timeout=10)
        rc = result.returncode
        if rc not in expected:
            raise ValueError((n,rows[:6],args,expected,rc,result.stderr,result.stdout[:250]))
        summary[str(rc)] += 1
        if rc != 20 and dst.exists() and dst.stat().st_size:
            raise ValueError("unexpected proof")
        if rc==1:
            return {}
        lines = result.stdout.splitlines()
        words = next(l for l in lines if l.startswith("c path ")).split()[1:]
        meta = dict(zip(words[::2],words[1::2]))
        if rc==10:
            verify_model(data,lines)
        if rc==20:
            # The pinned external checker aborted on a repeated-literal
            # input. Replay such CNFs directly with strict set semantics.
            if any(len(set(map(abs,c)))!=len(c) for c in rows):
                if not args or not args[0].startswith("--width") or () in rows:
                    raise ValueError("no independent replay for this input")
                summary["strict_only"] += 1
            else:
                try:
                    verify_lrat(src,dst)
                except ValueError as exc:
                    raise ValueError((n,rows[:8],dst.read_bytes()[:100])) from exc
                summary["lrat_check"] += 1
            if args and args[0].startswith("--width"):
                proof = dst.read_bytes().splitlines()
                if len(proof)!=int(meta["proof_steps"]):
                    raise ValueError("step count")
                if () not in rows:
                    if check(rows,proof)["rup"]!=len(proof):
                        raise ValueError("unexpected RAT")
                    for line in proof:
                        cid,*rest = map(int,line.split())
                        k = rest.index(0)
                        h = rest[k+1:-1]
                        if len(h)==1:
                            c = rows[h[0]-1]
                            if set(c)!=set(rest[:k]) or k>=len(c):
                                raise ValueError("bad normalization")
                            summary["normalized"] += 1
                        elif k>int(meta["induced"]) or len(h)!=2 or min(h)<1:
                            raise ValueError("bad bucket inference")
                    summary["strict"] += 1
                elif proof != [f"{len(rows)+1} 0 {rows.index(())+1} 0".encode()]:
                    raise ValueError("bad empty premise")
        return meta

    width = ["--width=20"]
    for i,(n,rows) in enumerate(tiny()):
        code = 10 if truth(n,rows) else 20
        for order in (None,nested(n,rows,incidence=bool(i%2))):
            run(n,rows,width,[code],order)
            summary["truth"] += 1
    for order in ([1],[1,1],[0,2],[3,1],[1,2,3],[2,"1x"]):
        run(2,[],width,[1],order)
    run(2,[],[],[1],[1,2])
    run(2,[],["--width=21"],[1])
    run(3,[(1,2,3)],["--width=1"],[0])
    run(23,[tuple(range(1,24))],width,[0])
    run(121,grid(11,False),width,[0],nested(121,grid(11,False)))
    run(4,[(1,-1,2,3,4)],["--width=0"],[10])
    run(1,[(1,),(-1,)],["--width=0"],[20])
    for s in range(3,11):
        for defect in (False,True):
            rows = grid(s,defect)
            for order in (None,nested(s*s,rows)):
                meta = run(s*s,rows,width,[20 if defect else 10],order)
                if order:
                    sizes = [len(t) for t in bags(s*s,rows,order)]
                    if (max(sizes),sum(1<<d for d in sizes)) != (int(meta["induced"]),int(meta["cells"])):
                        raise ValueError("native fill disagrees")
                grid_runs.append(dict(side=s,defect=defect,mode="nested" if order else "degree",
                                      **{k:int(meta[k]) for k in ("cells","induced","proof_steps","solve_us")}))
    cubes = []
    for side in range(3,8):
        for defect in (False,True):
            n,rows = cubic_grid(side,defect)
            for mode in ("degree","nested","incidence"):
                order = None if mode=="degree" else nested(n,rows,mode=="incidence")
                meta = run(n,rows,width,[0,20 if defect else 10],order)
                cubes.append(dict(side=side,n=n,defect=defect,mode=mode,path=meta["path"],
                                  **{k:int(meta[k]) for k in ("cells","induced","proof_steps","solve_us")}))
    for kind,(n,rows) in [("activation-hall",activation(6)), ("binary-hall",slots(3))]:
        for seed in range(5):
            for drop in ("","delete","duplicate"):
                sample = rows if not drop else rows[:-1] + ([rows[-2]] if drop=="duplicate" else [])
                meta = run(n,shuffled(n,sample,seed),[],[0,10] if drop else [20])
                if not drop and meta["path"]!=kind:
                    raise ValueError((kind,meta["path"]))
                controls.append([kind,seed,drop,meta["path"]])
    for n in (7,8):
        rows = list(product(*[(i,-i) for i in range(1,n+1)]))
        for drop in (False,True):
            meta = run(n,shuffled(n,rows[:-1] if drop else rows,30),[],[0,10] if drop else [20])
            controls.append(["parity",n,drop,meta["path"]])
    return dict(front=route.sha(route.FRONT),checker=route.sha(route.checker(True)),
                summary=summary,grid=grid_runs,cubic=cubes,controls=controls)


if __name__=="__main__":
    with TemporaryDirectory() as name:
        print(json.dumps(measure(Path(name)),indent=2))
