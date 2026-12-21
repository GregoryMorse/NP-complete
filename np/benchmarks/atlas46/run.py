"""Retrospective whole-column proof on the Study 43 locks."""

import json
import os
import tempfile
from pathlib import Path
from time import perf_counter as clock

from np.benchmarks.atlas33.strict import check
from np.native_sat.bench import checker, verify_lrat
from np.native_sat.build import sha

from .circuit import cases, cells, cnf, parse, products, rows, schedule
from .transport import Proof, column


def pair13(rs):
    dag = parse(rs)
    matches, _ = cells(dag)
    pp = [products(dag, o, 13) for o in (0, 1820)]
    carry = [[], []]
    for j in range(16):
        plans = []
        outputs = []
        for side in range(2):
            seq, w = schedule(matches, carry[side] + pp[side][j])
            if len(w) != 1:
                raise ValueError(("unreduced column", j, w))
            plans.append(seq)
            carry[side] = [c for _, _, c in seq]
            outputs.append(w[0])
        yield list(zip(pp[0][j], pp[1][j], strict=True)), plans, outputs


def compile_proof(p, plan):
    start = (([], []), {})
    log = []
    for j, (pairs, plans, outputs) in enumerate(plan):
        before = p.last
        chains, links, bits = column(p, start, pairs, plans)
        log.append(
            {
                "column": j,
                "products": len(pairs),
                "carry": list(map(len, chains)),
                "output": outputs,
                "steps": p.last - before,
                "bit_ids": [i for i, _ in bits],
            }
        )
        print(log[-1], flush=True)
        start = chains, links
    units = [(i, r) for i, r in enumerate(p.orig.db) if r and len(r) == 1]
    p.prove((), bits + units)
    return log


def run(i):
    case = cases[i]
    src = cnf(case["gbd"])
    rs = rows(i)
    with tempfile.TemporaryDirectory(dir=".") as name:
        proof = (
            Path(os.environ["ATLAS46_KEEP"])
            if "ATLAS46_KEEP" in os.environ
            else Path(name) / "out.lrat"
        )
        begin = clock()
        with proof.open("x", newline="\n") as out:
            if i == 1:
                from .booth import compile_proof as booth
                from .gates import Auxiliary

                p = Auxiliary(case["n"], rs, out)
                log = booth(p, rs)
            else:
                p = Proof(case["n"], rs, out)
                log = compile_proof(p, pair13(rs))
        emit = clock() - begin
        begin = clock()
        verify_lrat(src, proof, timeout=120)
        external = clock() - begin
        begin = clock()
        with proof.open("rb") as f:
            checked = check(rs, len(rs), f)
        replay = clock() - begin
        return {
            "index": i,
            "gbd": case["gbd"],
            "original": sha(src),
            "seconds": emit,
            "lrat_seconds": external,
            "strict_seconds": replay,
            "checked": checked,
            "proof": sha(proof),
            "bytes": proof.stat().st_size,
            "fresh": p.n - case["n"],
            "steps": p.last - len(rs),
            "stats": dict(p.stats),
            "columns": log,
            "checker": sha(checker(True)),
        }


if __name__ == "__main__":
    import sys

    width = int(sys.argv[1])
    result = run({13: 111, 16: 1}[width])
    Path(f"product{width}.json").write_text(json.dumps(result, indent=2) + "\n")
    del result["columns"]
    print(result)
