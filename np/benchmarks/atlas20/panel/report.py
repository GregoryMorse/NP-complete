"""Audit the archived pins, then score verified answers only. No native tools required."""
from collections import Counter
import hashlib
import json
from pathlib import Path
from statistics import median

HERE=Path(__file__).parent


def read(name):
    return json.loads((HERE/(name+".json")).read_bytes())


def digest(path):
    return hashlib.sha256(path.read_bytes().replace(b"\r\n",b"\n")).hexdigest()


def checked():
    selection,plan,inputs,data=map(read,("selection","freeze","inputs","measurements"))
    for name,obj,key in (("selection",plan,"selection"),("freeze",inputs,"plan"),("inputs",data,"lock")):
        if digest(HERE/(name+".json"))!=obj[key]:
            raise ValueError(f"{name} digest mismatch")
    cases=inputs["instances"]
    for c,r in zip(selection["instances"],cases,strict=True):
        if not all(r[k]==v for k,v in c.items()):
            raise ValueError("metadata changed")
    by={}
    for t in data["trials"]:
        arm,i=t["arm"],t["index"]
        key=arm,i
        if key in by or i<0 or t["gbd"]!=cases[i]["gbd"] or arm not in plan["arms"]:
            raise ValueError(key)
        if t["status"] in ("SAT","UNSAT"):
            if t["status"].lower()!=cases[i]["result"] or t["seconds"]>plan["seconds"]:
                raise ValueError("answer mismatch")
            if t["status"]=="SAT" and t["certificate"]!="model":
                raise ValueError("missing model check")
            if t["status"]=="UNSAT" and (t["certificate"] not in ("LRAT","DRAT")
                                        or not t["trace_bytes"] or len(t["proof_sha256"])!=64):
                raise ValueError("missing proof check")
        by[key]=t
    if len(by)!=len(plan["arms"])*len(cases):
        raise ValueError("incomplete")
    return cases,plan,by


def solved(t):
    return t["status"] in ("SAT","UNSAT")


def score(cases,plan,by):
    n=len(cases)
    lines=["# Atlas 2.0 label-disjoint pilot","","| Arm | SAT | UNSAT | Total | PAR-2 s | Check s | Peak GB |",
           "|---|---:|---:|---:|---:|---:|---:|"]
    for arm in plan["arms"]:
        rows=[by[arm,i] for i in range(n)]
        counts=Counter(r["status"] for r in rows)
        cost=sum(r["seconds"] if solved(r) else 2*plan["seconds"] for r in rows)
        check=sum(r.get("check_seconds",0) for r in rows)
        peak=max(r["peak"] for r in rows)/1e9
        lines.append(f"| {arm} | {counts['SAT']} | {counts['UNSAT']} | {sum(map(solved,rows))}/{n} | "
                     f"{cost:.2f} | {check:.2f} | {peak:.3f} |")
    lines+=["","PAR-2 sums elapsed solving seconds and twice the cutoff for each unverified "
            "input. Checking time is separate. Peak is the largest cgroup charge for an arm.",
            "","| Compared with 20 | Only 20 | Only comparator | Both | Neither |",
            "|---|---:|---:|---:|---:|"]
    for arm in plan["arms"]:
        if arm=="20":
            continue
        p=Counter((solved(by["20",i]),solved(by[arm,i])) for i in range(n))
        lines.append(f"| {arm} | {p[1,0]} | {p[0,1]} | {p[1,1]} | {p[0,0]} |")
    lines+=["","| Family | Input | Answer | "+" | ".join(plan["arms"])+" | 20 route |",
            "|---|---|---|"+"---:|"*len(plan["arms"])+"---|"]
    def fmt(r):
        return f"{r['seconds']:.3f}" if solved(r) else r["status"].replace("TIMEOUT","TO")
    for i,c in enumerate(cases):
        r=by["20",i]
        front=r["stages"][0]
        path=front["stats"].get("path",front["status"])
        if len(r["stages"])>1:
            path+=" → CDCL"
        timings=" | ".join(fmt(by[a,i]) for a in plan["arms"])
        lines.append(f'| {c["family"]} | `{c["gbd"][:8]}` | {c["result"]} | {timings} | {path} |')
    lines+=["","Timings are seconds. TO denotes the wall limit. Each input and arm ran once at seed zero.",
            "","| Arm | Frontend hits | Median frontend ms | Advised GB |",
            "|---|---:|---:|---:|"]
    for arm in plan["arms"]:
        trials=[by[arm,i] for i in range(n)]
        hits=sum(t.get("engine")=="front" and solved(t) for t in trials)
        ms=median(t["stages"][0]["seconds"] for t in trials)*1000
        advised=sum(s["stats"].get("advised",0) for t in trials for s in t["stages"])
        lines.append(f"| {arm} | {hits} | {ms:.2f} | {advised/1e9:.3f} |")
    return "\n".join(lines)+"\n"


if __name__=="__main__":
    print(score(*checked()),end="")
