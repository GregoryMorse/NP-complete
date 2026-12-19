"""Audit the nonclosing guarded trace by appending an independent root proof.

No new input axioms. The suffix uses original premise IDs only and a
disjoint extension range. A broken prefix must still fail checking.
"""
import json
from pathlib import Path
import subprocess
import tempfile

from .choice import EXE, CONFLICTS, MODES, base, inputs, parse, sha


def append(root, out, n, m, high, last):
    """Relocate a deletion-free independent LRAT proof after a partial one."""
    def shifted(x, bound, delta):
        if abs(x)<=bound:
            return x
        return x+delta if x>0 else x-delta
    for line in root:
        ident, *rest = map(int,line.split())
        index = rest.index(0)
        literals = [shifted(x,n,high-n) for x in rest[:index]]
        hints = [shifted(x,m,last-m) for x in rest[index+1:]]
        out.write((" ".join(map(str,[ident+last-m,*literals,0,*hints]))+"\n").encode())


def replay(src, d, meta, reference):
    prefix, root = d/"prefix", d/"root"
    n,m=meta["n"],meta["m"]
    for mode,dest,code in (("initial",root,20),("screen",prefix,0)):
        p=subprocess.run([EXE,"--wide","--verbose",f"--stop={CONFLICTS}","--cap-us=2000000",
                          *MODES[mode],src,dest],check=False,capture_output=True,timeout=100)
        if p.returncode!=code:
            raise RuntimeError(p.stderr[-200:])
        info=parse(p.stdout.decode().splitlines())
        if mode=="initial" and sha(root)!=reference[mode]["sha256"]:
            raise ValueError("root changed")
    def stable(items):
        return [{k:v for k,v in x.items() if k!="us"} for x in items]
    if stable(info["scans"])!=stable(reference["screen"]["scans"]):
        raise ValueError("guard sequence differs")
    if prefix.stat().st_size!=reference["screen"]["bytes"]:
        raise ValueError("prefix size differs")
    goals=[[-x for x in s["guard"]] for s in info["scans"] if "kind" in s]
    result=dict(binary=sha(EXE), root=sha(root), prefix=sha(prefix), bytes=prefix.stat().st_size)
    last, high, pos = m,n,0
    ids=[]
    with prefix.open("rb") as f:
        for line in f:
            clause, _=line.split(b" 0 ",1)
            label,*lits=map(int,clause.split())
            if label!=last+1:
                raise ValueError("nonconsecutive prefix")
            last=label
            high=max(high,*map(abs,lits))
            if len(ids)<len(goals) and lits==goals[len(ids)]:
                if not ids:
                    bad=pos+len(clause)+3
                ids.append(label)
            pos+=len(line)
    if not ids or len(ids)!=len(goals):
        raise ValueError("missing guarded clauses")
    with root.open("rb") as f,prefix.open("ab") as out:
        append(f,out,n,m,high,last)
    result.update(labels=ids,max_var=high,last_id=last,combined=sha(prefix))
    def check():
        r=subprocess.run([base.checker(True),src,prefix],capture_output=True,timeout=100)
        return r.returncode==0 and b"c VERIFIED" in r.stdout.splitlines()
    result["verified"]=check()
    # Corrupt only the first discharged clause's hint list, without
    # changing any IDs, literals, subsequent lines or the independent tail.
    with prefix.open("r+b") as f:
        f.seek(bad)
        hints=f.readline()
        if not hints.strip().endswith(b" 0"):
            raise ValueError("expected nonempty proof hints")
        f.seek(bad)
        f.write(b" "*(len(hints)-2)+b"0\n")
    result["bad_accepted"]=check()
    if not result["verified"] or result["bad_accepted"]:
        raise ValueError(result)
    return result


if __name__=="__main__":
    key="6ddda968"
    row=inputs()[key]
    src=base.cnf(row["gbd"])
    reference=json.loads(Path("choice.json").read_bytes())
    if sha(src)!=row["sha256"] or sha(EXE)!=reference["binary"]:
        raise ValueError("input drift")
    with tempfile.TemporaryDirectory(dir=".") as name:
        case=replay(src,Path(name),row,{c["mode"]:c for c in reference["cases"] if c["key"]==key})
        base.save(Path("replay.json"),case)
