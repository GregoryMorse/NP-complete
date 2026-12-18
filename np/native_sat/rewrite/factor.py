"""Adapt CaDiCaL factor output to original-variable models and ordered LRAT blocks."""
from pathlib import Path
from time import perf_counter


def project_model(src: Path, answer: Path, target: Path):
    with src.open("rb") as f:
        n=int(next(l.split()[2] for l in f if l.split()[:2]==[b"p",b"cnf"]))
    # The backend prints extension IDs above the reserved input range with
    # --modelalllits. The caller still checks all n literals and clauses.
    done=False
    with answer.open(encoding="ascii") as f,target.open("x",encoding="ascii") as out:
        print("s SATISFIABLE",file=out)
        for line in f:
            if not line.startswith("v "):
                continue
            keep=[]
            for l in map(int,line.split()[1:]):
                if done:
                    raise ValueError("trailing model literal")
                if abs(l)<=n:
                    keep.append(l)
                done=l==0
            if keep:
                print("v",*keep,file=out)
    if not done:
        raise ValueError("unterminated model")


def ordered_line(line):
    """Sort RAT groups by premise ID. Never reorder RUP hints within a group."""
    if b" -" not in line:
        return line
    clause,sep,tail=line.partition(b" 0 ")
    if not sep or b"-" not in tail:
        return line
    tokens=tail.split()
    if not tokens or tokens.pop()!=b"0":
        raise ValueError("unterminated RAT hint list")
    starts=[i for i,t in enumerate(tokens) if t.startswith(b"-")]
    groups=[tokens[i:j] for i,j in zip(starts,starts[1:]+[len(tokens)])]
    ordered=sorted(groups,key=lambda g:-int(g[0]))
    if groups==ordered:
        return line
    return clause+sep+b" ".join(tokens[:starts[0]]+[t for g in ordered for t in g]+[b"0\n"])


def order_rat(src, dst, cutoff=None):
    changes=0
    with src.open("rb") as f,dst.open("xb") as out:
        for i,line in enumerate(f):
            if cutoff is not None and i%4096==0 and perf_counter()>=cutoff:
                raise TimeoutError("factor proof conversion")
            fixed=ordered_line(line)
            changes+=line!=fixed
            out.write(fixed)
    return changes
