"""Reproducible, deliberately exposed decision prefixes for the live driver."""
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from np.native_sat import route
from np.tests.test_native_live import LIVE, examples, encode


def fixtures():
    for name, (n,rows) in examples():
        g=n+1
        gated=[list(c)+[-g] for c in rows]
        yield name,"learnt-unit",encode(g+1,gated+[[g,g+1],[g,-g-1]]),1,[-g]
        yield name,"two-branches",encode(g,gated+[list(c)+[g] for c in rows]),0,[g]
        if name=="clique":
            a,b=rows.pop(7)
            rows.extend([[a,b,g],[a,b,-g]])
            yield name,"learnt-binary",encode(g,rows),1,[-a,-b]


def record(data,first,choices,mode):
    with TemporaryDirectory(dir=route.WORK) as d:
        src,proof=Path(d)/"input.cnf",Path(d)/"proof"
        src.write_bytes(data)
        cmd=[LIVE,f"--first={first}","--cap-us=200000"]
        if mode!="active":
            cmd.append("--"+mode)
        if mode!="plain":
            cmd.extend(f"--prefer={x}" for x in choices)
        result=subprocess.run([*cmd,src,proof],capture_output=True,timeout=20)
        lines=result.stdout.decode().splitlines()
        if result.returncode!=20 or "s UNSATISFIABLE" not in lines:
            raise RuntimeError(result.stderr[:160])
        route.verify_lrat(src,proof,timeout=20)
        metrics=next(s for s in lines if s.startswith("c mode ")).split()[3:]
        stats=dict(zip(metrics[::2],map(int,metrics[1::2]),strict=True))
        return dict(status="VERIFIED",sha256=route.sha(proof),bytes=proof.stat().st_size,
                    conflicts=stats["conflicts"],decisions=stats["decisions"],
                    hooks=[s for s in lines if s.startswith("c hook ")])


if __name__=="__main__":
    cases=[dict(kind=k,case=label,first=first,prefer=choices,
                arms={m:record(data,first,choices,m) for m in ["plain","observer","active"]})
           for k,label,data,first,choices in fixtures()]
    print(json.dumps(dict(binary=route.sha(LIVE),checker=route.sha(route.checker(True)),
                          cases=cases),indent=2))
