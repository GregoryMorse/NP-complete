"""Retired input screen. Keep the 1.0 misses separate from the held-out comparison."""
from collections import Counter
import json
from pathlib import Path
import tempfile
import time

from np.benchmarks.atlas08 import panel as old
from np.competitive_sat import read_dimacs
from np.native_sat import route
from np.native_sat.bench import verify_lrat, verify_model
from np.native_sat.build import sha
from np.native_sat.rewrite.run import screen
from .discovery import panel, measure


def gate_counts(n, rows):
    """Check a topological numbering and the complete local gate signatures."""
    triples = {}
    binary = {tuple(sorted(cl)) for cl in rows if len(cl)==2}
    for cl in rows:
        if len(cl)==3:
            triples.setdefault(tuple(sorted(map(abs,cl))),[]).append(cl)
    depth, nonlinear = [0]*(n+1), [0]*(n+1)
    fanout, kinds, seen = Counter(), Counter(), set()
    for (a,b,y), clauses in sorted(triples.items(),key=lambda item:item[0][-1]):
        if not 0<a<b<y<=n or y in seen:
            raise ValueError("not a topological functional table")
        seen.add(y)
        if len(clauses)==4:
            if len({tuple(sorted(c)) for c in clauses})!=4 or len({
                    sum(l<0 for l in c)%2 for c in clauses})!=1:
                raise ValueError("incomplete XOR")
            kinds["xor"]+=1
            nonlinear[y]=max(nonlinear[a],nonlinear[b])
        elif len(clauses)==1:
            cl=clauses[0]
            z=next(l for l in cl if abs(l)==y)
            if not all(tuple(sorted((-z,-x))) in binary for x in cl if x!=z):
                raise ValueError("missing gate implication")
            kinds["binary_backed"]+=1
            fanout.update((a,b))
            nonlinear[y]=max(nonlinear[a],nonlinear[b])+1
        else:
            raise ValueError("unrecognized table")
        depth[y]=1+max(depth[a],depth[b])
    return dict(inputs=n-len(seen),units=sum(len(c)==1 for c in rows),
                nonlinear_depth=max(nonlinear),depth=max(depth),
                max_direct_nonlinear_fanout=max(fanout.values(),default=0),**kinds)


def diagnose(c):
    src=old.cnf(c["gbd"])
    if sha(src)!=c["sha256"]:
        raise ValueError("input changed")
    result=dict(gbd=c["gbd"],family=c["family"])
    if c["family"] in {"xor-shifting","random-graph-xorsat","chnl","exam-scheduling",
                       "clique-coloring","graph-coloring","cardinality-constraints"}:
        with src.open() as f:
            formula=read_dimacs(f)
        if (formula.nvars,len(formula.clauses))!=(c["n"],c["m"]):
            raise ValueError("input dimensions changed")
        result["widths"]=dict(sorted(Counter(map(len,formula.clauses)).items()))
        if c["family"]=="xor-shifting":
            result["dag"]=gate_counts(c["n"],formula.clauses)
        del formula
    with tempfile.TemporaryDirectory() as work:
        root=Path(work)
        limit,_=screen(src)
        start=time.perf_counter()
        status,end,stats=route.attempt("front",src,root,start+limit,0)
        result.update(status=status,seconds=end-start,cap=limit)
        if stats:
            result.update(path=stats["path"],counts={k:stats[k] for k in (
                "clique","capacity","lifted","hall","rank","proof_steps","projected")})
        if status in ("SAT","UNSAT"):
            if status.lower()!=c["result"]:
                raise ValueError("wrong answer")
            check=time.perf_counter()
            cert=root/("proof" if status=="UNSAT" else "answer")
            if status=="UNSAT":
                verify_lrat(src,cert,timeout=60)
                result["certificate"]="LRAT"
            else:
                with src.open("rb") as cnf,cert.open() as answer:
                    verify_model(cnf,(line.rstrip() for line in answer))
                result["certificate"]="model"
            result.update(check_s=time.perf_counter()-check,sha256=sha(cert),bytes=cert.stat().st_size)
    print(c["family"],status,result.get("path"),flush=True)
    return result


if __name__=="__main__":
    cases=panel()
    earlier=next(c for c in old.cases(0)+old.cases(1) if c["family"]=="xor-shifting")
    for x in cases:
        if not old.cnf(x["gbd"]).exists():
            old.get({k:x[k] for k in ("gbd","filename","isohash","family","result")})
    data=dict(retired=[diagnose(c) for c in cases],prior=diagnose(old.get(earlier)))
    Path("retired11.json").write_text(json.dumps(data,indent=2)+"\n")
    Path("after.json").write_text(json.dumps(list(map(measure,cases)),indent=2)+"\n")
