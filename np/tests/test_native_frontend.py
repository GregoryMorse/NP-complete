"""Cross-domain frontend tests with independent replay and model checks."""
from itertools import combinations, permutations, product
from pathlib import Path
from random import Random
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from np.competitive_sat import verify_drat
from np.native_sat import route
from np.native_sat.bench import checker, executable, verify_lrat, verify_model
from np.native_sat.build import WORK


def encode(n, rows, seed=None):
    if seed is not None:
        rng = Random(seed)
        renaming = [v*rng.choice((-1,1)) for v in range(1,n+1)]
        rng.shuffle(renaming)
        rows = [[renaming[abs(v)-1]*(1 if v>0 else -1) for v in c] for c in rows]
        for c in rows:
            rng.shuffle(c)
        rng.shuffle(rows)
    text = [f"p cnf {n} {len(rows)}"]
    for row in rows:
        text.append(" ".join(map(str, [*row, 0])))
    return ("\n".join(text)+"\n").encode()


def table(xs, forbidden):
    return [tuple(-v if b else v for b,v in zip(bits,xs,strict=True))
            for bits in product(range(2),repeat=len(xs)) if forbidden(bits)]


def complete_graph(width):
    edges = {e:i+1 for i,e in enumerate(combinations(range(width+1),2))}
    rows=[]
    for v in range(width+1):
        xs=[x for e,x in edges.items() if v in e]
        rows.extend(table(xs, lambda bits: sum(bits)%2 != int(v==0)))
    return len(edges), rows


def nonlinear():
    # Three independent coordinates. The pair is an AND, shared between
    # unequal tables. The last row forces its value to one.
    a=table([1,2,3,4], lambda x: ((x[0]&x[1]) ^ x[2] ^ x[3]) != 0)
    b=table([1,2,3], lambda x: ((x[0]&x[1]) ^ x[2]) != 1)
    c=table([3,4], lambda x: (x[0]^x[1]) != 1)
    return a+b+c


def predecessor(n=5):
    vertices=list(range(n))
    edge={e:i+1 for i,e in enumerate(permutations(vertices,2))}
    lifted=[]
    for i,j in combinations(vertices,2):
        lifted.append([-edge[i,j],-edge[j,i]])
    for i,j,k in permutations(vertices,3):
        lifted.append([-edge[i,j],-edge[j,k],edge[i,k]])
    for v in vertices:
        lifted.append([edge[(v+j)%n,v] for j in (1,2,3)])
    rows=[]
    for c in lifted:
        raw=[v for x in c for v in (2*abs(x)-1,2*abs(x))]
        rows.extend(table(raw, lambda b: all((b[2*j]^b[2*j+1])==(x<0)
                                           for j,x in enumerate(c))))
    return 2*len(edge),rows


def board(n, holes):
    cells = set(product(range(n),repeat=2))-set(holes)
    inc={cell:[] for cell in sorted(cells)}
    edges=0
    for i,j in inc:
        for v in ((i+1,j),(i,j+1)):
            if v in inc:
                edges+=1
                inc[i,j].append(edges)
                inc[v].append(edges)
    rows=[]
    for xs in inc.values():
        rows.append(xs)
        rows.extend((-x,-y) for x,y in combinations(xs,2))
    return edges,rows


class FrontTests(unittest.TestCase):
    def checked(self,data,answer,*,lrat=True,integrated=False,args=()):
        with tempfile.TemporaryDirectory(dir=WORK) as tmp:
            src,proof=Path(tmp)/"test.cnf", Path(tmp)/"new.trace"
            src.write_bytes(data)
            exe=executable("atlas") if integrated else route.FRONT
            cmd=[exe,*(["--lrat"] if lrat else []),*args,src,proof]
            result=subprocess.run(cmd,capture_output=True,timeout=15)
            self.assertEqual(result.returncode,answer,result.stderr)
            lines=result.stdout.decode().splitlines()
            armed = lrat and not integrated
            self.assertEqual(lines.count("c proof-ready"), int(armed and answer==20), lines[:3])
            if answer==20:
                if lrat:
                    verify_lrat(src,proof,timeout=15)
                else:
                    verify_drat(checker(False),src,proof,timeout=15)
            elif answer==10:
                verify_model(data,lines)
            else:
                self.assertIn("s UNKNOWN",lines)
                self.assertEqual(proof.read_bytes(),b"")
            fields=next(x for x in lines if x.startswith("c path ")).split()[1:]
            return dict(zip(fields[::2],fields[1::2],strict=True))

    def test_direct_parity(self):
        for d in (4,5,6):
            n,rows=complete_graph(d)
            for lrat in (False,True):
                stats=self.checked(encode(n,rows+[rows[0]],seed=d),20,lrat=lrat)
                self.assertEqual((stats["path"],int(stats["wide"])),("graph",d+1))
                self.assertEqual(int(stats["split_steps"]),(d+1)*(4*(d-3)+2**d-8))
            self.checked(encode(n,rows[1:]),0,args=("--no-affine",))

    def test_delayed_proof_replaces_prefix(self):
        n,rows=complete_graph(5)
        for lrat in (False,True):
            stats=self.checked(encode(n,rows,seed=109),20,lrat=lrat,
                               integrated=True,args=("--after=1",))
            self.assertEqual((stats["path"],stats["warmup"]),("graph","1"))

    def test_shared_coordinates(self):
        for seed in range(6):
            stats=self.checked(encode(4,nonlinear(),seed),10)
            self.assertEqual((stats["path"],stats["blocks"],stats["rank"]),("factored","3","3"))
        self.checked(encode(4,nonlinear()+[(-4,)]),0)
        self.checked(encode(4,nonlinear()),0,args=("--no-tables",))

    def test_order_and_missing_premises(self):
        n,rows=predecessor()
        for fmt in (True,False):
            stats=self.checked(encode(n,rows,71),20,lrat=fmt)
            self.assertEqual((stats["path"],stats["order"]),("order","5"))
        self.checked(encode(n,rows[1:]),0)
        self.checked(encode(n,rows[:-8]),0)
        self.checked(encode(n,rows),0,args=("--no-graph",))

    def test_sparse_board_and_near_miss(self):
        for n in (4,6,12):
            size,rows=board(n,[(0,0),(n-1,n-1)])
            result=self.checked(encode(size,rows,seed=n),20)
            self.assertGreater(int(result["incidence"]),0)
        n,rows=board(6,[(0,0),(5,5)])
        self.checked(encode(n,rows,seed=22),20,lrat=False)
        self.checked(encode(*board(6,[]),seed=71),0)
        self.checked(encode(*board(6,[(0,0),(0,1)]),seed=63),0)

    def test_binary_rows_signs(self):
        # K(3,2) with one edge variable per cell.
        rows=[]
        for c in ((1,2),(3,4),(5,6),(1,3,5),(2,4,6)):
            rows.append(c)
            rows.extend((-i,-j) for i,j in combinations(c,2))
        for mask in range(64):
            signed=[[(-v if mask>>(abs(v)-1)&1 else v) for v in c] for c in rows]
            self.checked(encode(6,signed),20)

    def test_isolated_fallback(self):
        with tempfile.TemporaryDirectory(dir=WORK) as tmp:
            tmp=Path(tmp)
            src=tmp/"in.cnf"
            src.write_bytes(encode(1,[(1,),(-1,)]))
            for name in ("kissat","cadical"):
                if not route.BINARIES[name].exists():
                    continue
                dest=tmp/name
                row=route.solve(src,dest,backend=name,front_ms=5000)
                self.assertEqual(row["status"],"UNSAT")
                self.assertEqual([x["status"] for x in row["stages"]],["UNKNOWN","UNSAT"])
                self.assertFalse((dest/"front").exists())

    def test_timeout_discards_partial_output(self):
        with tempfile.TemporaryDirectory(dir=WORK) as tmp:
            tmp=Path(tmp)
            src=tmp/"in.cnf"
            src.write_bytes(encode(2,[(1,2)]))
            actual=route.attempt
            def interrupted(engine,src,folder,deadline,seed,**kw):
                if engine=="front":
                    (folder/"proof").write_text("interrupted")
                    return "TIMEOUT",deadline,{}
                self.assertFalse((folder.parent/"front").exists())
                return actual(engine,src,folder,deadline,seed,**kw)
            with patch.object(route,"attempt",interrupted):
                row=route.solve(src,tmp/"solve")
                self.assertEqual(row["status"],"SAT")
                self.assertEqual(row["engine"],"cadical")
