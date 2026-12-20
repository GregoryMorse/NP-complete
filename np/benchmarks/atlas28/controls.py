"""Exhaustive small netlist checks for the two offline executables."""
from itertools import product
from pathlib import Path
import json
import random
import subprocess
from tempfile import TemporaryDirectory


def write_cnf(path, n, rows):
    path.write_text(f"p cnf {n} {len(rows)}\n"+"".join(
        " ".join(map(str,row))+" 0\n" for row in rows),encoding="ascii")


def models(n,rows,assignments):
    for bits in product((False,True),repeat=n):
        if all(any(bits[abs(x)-1]==(x>0) for x in c) for c in rows):
            yield tuple(bits[i-1] for i in assignments)


def verify(rows, n, seed, path, corrupt=False):
    rng = random.Random(seed)
    rows = [list(c) for c in rows]
    rng.shuffle(rows)
    for row in rows:
        rng.shuffle(row)
    src = path/"case.cnf"
    write_cnf(src,n,rows)
    stem = path/"image"
    out = subprocess.check_output(["./functional",src,"both",stem], timeout=10)
    data = json.loads(out)
    def replay():
        return subprocess.run(["./replay",src,stem],capture_output=True,timeout=10)
    if replay().returncode:
        raise ValueError("valid projection rejected")
    wires = [tuple(map(int,r.split())) for r in stem.with_suffix(".map").read_text().splitlines()]
    variables = [i for i in range(1,n+1) if i not in {abs(x) for x,_ in wires}]
    projected = [list(map(int,line.split()[:-1])) for line in
                 stem.with_suffix(".cnf").read_text().splitlines()[1:]]
    before = list(models(n,rows,variables))
    after = set(models(n,projected,variables))
    if not before or len(before)!=len(after) or set(before)!=after:
        raise ValueError("model sets differ on the retained wires")
    if corrupt:
        for ext in (".map",".cnf",".lrat"):
            item = stem.with_suffix(ext)
            original = item.read_bytes()
            if ext==".map":
                item.write_text("4 -5\n",encoding="ascii")
            elif ext==".cnf":
                write_cnf(item,n,[[1]])
            else:
                item.write_bytes(b"")
            if replay().returncode!=1:
                raise ValueError(f"{ext} corruption accepted")
            item.write_bytes(original)
    return data


def main():
    def gate(z,x,y):
        return [[z,-x,-y],[-z,x],[-z,y]]
    def mux(z,g,x,y):
        return [[-g,-x,z],[-g,x,-z],[g,-y,z],[g,y,-z]]
    bucket = [
        (gate(4,1,-2)+gate(5,1,-2),1,0),
        (gate(-4,1,-2)+gate(5,1,-2)+[[4,5]],1,0),
        (gate(-4,1,-2)+gate(5,1,-2)[:-1],0,0),
        (mux(4,1,-2,3)+mux(-5,1,-2,3),0,1),
        (mux(4,1,2,-3)+mux(5,-1,-3,2),0,1),
        (mux(4,1,2,2),0,1),
        (mux(4,1,2,-3)+mux(5,1,2,-3)[:-1],0,0),
        ([[6],[-6,7]]+[c+[-7] for c in gate(4,1,-2)+gate(5,1,-2)],1,0),
    ]
    for j,(rows,a,b) in enumerate(bucket):
        for seed in range(4):
            with TemporaryDirectory() as work:
                row=verify(rows,7,seed,Path(work),not (j or seed))
                if (row["and_aliases"],row["mux_aliases"])!=(a,b):
                    raise ValueError((j,seed,row))
    print("32 model-set controls and 3 negative replays passed")


if __name__=="__main__":
    main()
