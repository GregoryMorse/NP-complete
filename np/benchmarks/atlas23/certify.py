"""Run the optional Cube proof experiment. Only an external check gets credit."""
import argparse
from hashlib import file_digest
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from time import perf_counter

from .index import prepare
from ..atlas22.study import LOCK
from ..atlas22.decoder import require


def digest(path):
    with path.open("rb") as f:
        return file_digest(f,"sha256").hexdigest()


def read_input(path):
    require(path.stat().st_size <= 8_000_000, "input exceeds experiment bound")
    rows = []
    header = None
    with path.open("rb") as f:
        for line in f:
            s = line.split()
            if not s or s[0] == b"c":
                continue
            if header is None:
                require(s[:2] == [b"p", b"cnf"] and len(s)==4, "expected DIMACS header")
                n,m = map(int,s[2:])
                require(0<n<=32_000 and 0<m<=200_000, "unsupported dimensions")
                header = {"n":n,"m":m}
                continue
            require(s[-1]==b"0", "expected one clause per line")
            row = tuple(map(int,s[:-1]))
            require(row and all(0<abs(x)<=n for x in row) and
                    len(set(map(abs,row)))==len(row), "expected simple clauses")
            rows.append(row)
    require(header is not None and len(rows)==header["m"], "clause count")
    return header,rows


def verify(checker,src,proof):
    start = perf_counter()
    run = subprocess.run([checker,src,proof],capture_output=True,timeout=300)
    elapsed = perf_counter()-start
    lines = run.stdout.splitlines()
    require(run.returncode==0 and b"c VERIFIED" in lines and
            not any(b"WARNING" in x or b"ERROR" in x for x in lines),
            "independent replay failed")
    return elapsed


def report(stderr):
    stages = {}
    for line in stderr.decode("ascii").splitlines():
        xs = line.split()
        name = "join" if xs[0]=="front" else xs.pop(0)
        stages[name] = {k:int(v) for k,v in zip(xs[::2],xs[1::2],strict=True)}
    require(set(stages)=={"suffix","join","tree","future","final"}, "unexpected emitter report")
    return stages


def certify(src, emitter, checker, output=None, expected=None, negative=False, raw=False, decoder=None):
    if output is not None:
        require(not output.exists(), "proof destination exists")
    original = digest(src)
    if expected is not None:
        require(original==expected, "input lock mismatch")
    with TemporaryDirectory(dir=output.parent if output else Path(".")) as tmp:
        work = Path(tmp)
        idx = work/"source.idx"
        proof = work/"proof.lrat"
        t0 = perf_counter()
        header,rows = read_input(src)
        with idx.open("w",encoding="ascii",newline="\n") as f:
            for record in prepare(header,rows):
                print(*record,file=f)
        t1 = perf_counter()
        with idx.open("rb") as i, proof.open("wb") as o:
            flags = (["--raw"] if raw else [])+(["--binary"] if decoder else [])
            run = subprocess.run([emitter,*flags],stdin=i,stdout=o,stderr=subprocess.PIPE,
                                 check=True,timeout=180)
        t2 = perf_counter()
        stages = report(run.stderr)
        require(stages["final"]["bytes"]==proof.stat().st_size, "trace size mismatch")
        encoded = proof
        extra = {}
        if decoder:
            proof = work/"decoded.lrat"
            with encoded.open("rb") as i, proof.open("xb") as o:
                subprocess.run([decoder,str(header["m"])],stdin=i,stdout=o,
                               check=True,timeout=120)
            extra = dict(decode_s=perf_counter()-t2,decoded=digest(proof),
                         decoded_bytes=proof.stat().st_size)
        elapsed = verify(checker,src,proof)
        require(digest(src)==original, "input changed during replay")
        rec = dict(input=original, index=digest(idx), proof=digest(encoded), **header, **extra,
                   stages=stages, index_s=t1-t0, emit_s=t2-t1, check_s=elapsed,
                   verdict="VERIFIED")
        if negative:
            # Replace the first hint list with an unrelated non-unit
            # original clause. Require explicit proof rejection.
            with proof.open("rb") as f:
                first = list(map(int,f.readline().split()))
            clause = first[1:first.index(0)]
            other = next(j for j,r in enumerate(rows,1)
                         if len(r)>1 and set(map(abs,r)).isdisjoint(map(abs,clause)))
            require(output is None,"corruption controls use disposable traces only")
            with proof.open("r+b") as f:
                n = len(f.readline())
                line = " ".join(map(str,[first[0],*clause,0,other,0])).encode()
                require(len(line)<n, "invalid mutation size")
                f.seek(0)
                f.write(line.ljust(n-1)+b"\n")
            run = subprocess.run([checker,src,proof],capture_output=True,timeout=30)
            rejection = run.stdout
            require(run.returncode!=0 and b"c NOT VERIFIED" in rejection.splitlines() and
                    b"failed while checking clause" in rejection, "corruption was not rejected")
            rec["rejected_hint"] = other
        if output is not None:
            # Temporary file is on the same volume. Never replace another file.
            os.link(encoded,output)
        return rec


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cnf",type=Path,nargs="?")
    parser.add_argument("--proof",type=Path)
    parser.add_argument("--panel",action="store_true")
    parser.add_argument("--raw",action="store_true",help="uncompressed ablation")
    parser.add_argument("--binary",metavar="DECODER",type=Path,help="write binary LRAT and replay via atlas-decode")
    parser.add_argument("--emit",type=Path,default=Path("emit"))
    parser.add_argument("--check",type=Path,default=Path("lrat-check"))
    args = parser.parse_args()
    emitter,checker = args.emit.resolve(strict=True),args.check.resolve(strict=True)
    decoder = args.binary.resolve(strict=True) if args.binary else None
    if args.panel:
        if args.cnf or args.proof:
            parser.error("--panel uses cases/<gbd>.cnf and discards proofs")
        data = dict(emitter=digest(emitter),checker=digest(checker),raw=args.raw,cases={})
        name_out = "raw.json" if args.raw else "proofs.json"
        if decoder:
            data["decoder"] = digest(decoder)
            reference = json.loads(Path(__file__).with_name(name_out).read_bytes())
        for item in json.loads(LOCK.read_bytes())["instances"]:
            if item["family"]!="rubikcube":
                continue
            name = item["gbd"]
            src = Path("cases")/(name+".cnf")
            record = certify(src,emitter,checker,expected=item["sha256"],negative=True,raw=args.raw,decoder=decoder)
            if decoder:
                require(record["decoded"]==reference["cases"][name]["proof"], "replay differs from text archive")
            data["cases"][name] = record
            print(name,record["verdict"],record["proof"],flush=True)
        require(len(data["cases"])==2,"incomplete run")
        with Path(("binary-" if decoder else "")+name_out).open("x",encoding="ascii",newline="\n") as dst:
            json.dump(data,dst,indent=2)
            dst.write("\n")
    else:
        if args.cnf is None:
            parser.error("supply a CNF or use --panel")
        print(json.dumps(certify(args.cnf,emitter,checker,args.proof,raw=args.raw,decoder=decoder),indent=2))


if __name__=="__main__":
    main()
