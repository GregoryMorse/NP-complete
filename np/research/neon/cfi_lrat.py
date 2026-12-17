"""Shallow support-tree refutation compiled to LRAT on the original CFI input.

The quotient and search tree only guide proof discovery. The emitted proof
uses original signed variables and original input clause identifiers.
"""
from array import array
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import sys
import time

from np.preprocessing import double_matching
from np.research.neon.cfi_cells import rows
from np.research.neon.cfi_hall import DIGEST, quotient
from np.research.neon.cfi_support import bits


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()


def relation(graph):
    support = quotient(graph)
    k = len(graph.cells)
    cells = [pair for row in graph.cells for pair in row]
    masks = [sum(1<<x for x in range(k*k) if x//k==i) for i in range(k)]
    masks += [sum(1<<x for x in range(k*k) if x%k==j) for j in range(k)]
    compatible = [sum(mask<<(k*i) for i,mask in enumerate(row)) for row in support]
    return cells,masks,compatible


def plan(masks,compatible,root=0,limit=3):
    """Branch on an uncovered row. At a leaf some row has no support."""
    calls = 0
    def search(chosen,live,depth):
        nonlocal calls
        calls += 1
        choices = []
        for i,row in enumerate(masks):
            if row & chosen:
                continue
            candidates = row & live
            if not candidates:
                return i,{}
            if depth:
                choices.append((candidates.bit_count(),i,candidates))
        failed = 0
        for _,i,candidates in sorted(choices):
            # A failed child is the same subproblem in every row containing it.
            if candidates & failed:
                continue
            children = {}
            for x in bits(candidates):
                sub = search(chosen | (1<<x),live & compatible[x],depth-1)
                if sub is None:
                    failed |= 1<<x
                    break
                children[x] = sub
            else:
                return i,children
        return None

    subtrees,depths = {},Counter()
    for x in bits(masks[root]):
        for d in range(limit+1):
            t = search(1<<x,compatible[x],d)
            if t is not None:
                subtrees[x] = t
                depths[d] += 1
                break
        else:
            raise RuntimeError(f"search limit on root cell {x}")
    return (root,subtrees),dict(sorted(depths.items())),calls


def index(a,b):
    # Packed triangular storage, variable IDs are one-based.
    i,j = abs(a),abs(b)
    if i>j:
        i,j = j,i
    if i==j:
        raise ValueError("unexpected self edge")
    return (j-1)*(j-2)//2+i-1


def reasons(path,cells,masks):
    n = 2*len(cells)
    ids = array("I",[0])*(n*(n-1)//2)
    lookup = {frozenset(l for v in bits(row) for l in cells[v]):i for i,row in enumerate(masks)}
    row_ids = [0]*len(masks)
    oriented = {abs(l):l for pair in cells for l in pair}
    count = 0
    with path.open("rb") as f:
        for count,c in enumerate(rows(f),1):
            if len(c)==2:
                a,b = c
                if oriented[abs(a)]!=-a or oriented[abs(b)]!=-b:
                    raise ValueError("wrong binary polarity")
                ids[index(a,b)] = count
            else:
                row_ids[lookup[frozenset(c)]] = count
    if not all(row_ids):
        raise ValueError("missing original row")
    return count,ids,row_ids


def compile_lrat(tree,cells,masks,base,ids,row_ids,out):
    """Eliminate children before their parent. Every step is RUP."""
    last = base
    widths = Counter()
    hint_counts = Counter()
    def emit(node,path):
        nonlocal last
        i,children = node
        hints = []
        for v in bits(masks[i]):
            for b in cells[v]:
                if v in children:
                    hints.append(emit(children[v],path+(b,)))
                else:
                    for a in path:
                        c = ids[index(a,b)]
                        if c:
                            hints.append(c)
                            break
                    else:
                        raise ValueError("unjustified missing branch")
        hints.append(row_ids[i])
        last += 1
        widths[len(path)] += 1
        hint_counts[len(hints)] += 1
        clause = [-l for l in path]
        line = [last,*clause,0,*hints,0]
        out.write((" ".join(map(str,line))+"\n").encode("ascii"))
        return last
    emit(tree,())
    return dict(additions=last-base,width_histogram=dict(sorted(widths.items())),
                hint_histogram=dict(sorted(hint_counts.items())),final_id=last)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cnf",type=Path)
    parser.add_argument("proof",type=Path)
    args = parser.parse_args()
    start = time.perf_counter()
    if sha(args.cnf)!=DIGEST:
        raise ValueError("wrong input")
    with args.cnf.open("rb") as f:
        graph = double_matching.recover(8192,rows(f))
    if not graph:
        raise ValueError("failed structural guard")
    cells,masks,compatible = relation(graph)
    loaded = time.perf_counter()
    tree,depths,calls = plan(masks,compatible)
    planned = time.perf_counter()
    count,ids,row_ids = reasons(args.cnf,cells,masks)
    indexed = time.perf_counter()
    with args.proof.open("xb") as out:
        report = compile_lrat(tree,cells,masks,count,ids,row_ids,out)
    end = time.perf_counter()
    report.update(input_sha256=DIGEST,input_clauses=count,search_calls=calls,
                  depth_after_root=depths,root=0,proof_bytes=args.proof.stat().st_size,
                  proof_sha256=sha(args.proof),script_sha256=sha(Path(__file__)),
                  seconds=dict(guard_and_quotient=loaded-start,plan=planned-loaded,
                               index=indexed-planned,emit=end-indexed,total=end-start))
    if sys.platform=="linux":
        import resource
        report["max_rss_bytes"] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss*1024
    print(json.dumps(report,indent=2))


if __name__=="__main__":
    main()
