"""Exact-count prefix recovery and original-clause proofs on small inputs."""
from itertools import combinations
from pathlib import Path
from random import Random
import subprocess
from tempfile import TemporaryDirectory
import unittest

from np.benchmarks.atlas33.strict import check, clauses
from np.benchmarks.atlas36.audit import machine
from np.native_sat import route
from np.tests.test_native_frontend import encode


def graph(n,k,h):
    rows = list(machine(n,k))
    rows.extend((-a,-b) for a,b in combinations(range(1,n+1),2) if (a-b)%h==0)
    return rows


def cost(n,k,h):
    r = h+1
    tag = r*(n-k+1)+r*n+h*h*r//2
    flags = h*r+r+h+2*k*(n-k+1)+2*r
    hall = (11*h**3-6*h*h-2*h)//3
    return tag+flags+hall


def accepts(rows,n,k,chosen):
    on = set(chosen)
    base = n
    for i in range(1,n+1):
        on.add(base+1+sum(v<=i for v in chosen))
        base += min(i,k)+1
    return all(any((abs(x) in on)==(x>0) for x in c) for c in rows)


class PrefixTests(unittest.TestCase):
    def run_case(self,n,k,rows,seed,flags=()):
        with TemporaryDirectory(dir=route.WORK) as d:
            src, proof = Path(d)/"input.cnf", Path(d)/"proof"
            variables = n*(k+2)-k*(k-1)//2
            data = encode(variables,rows,seed)
            src.write_bytes(data)
            p = subprocess.run([route.FRONT,"--lrat",*flags,src,proof],
                               capture_output=True,timeout=10)
            self.assertIn(p.returncode,(0,10,20),p.stderr)
            lines=p.stdout.decode().splitlines()
            fields=next(x for x in lines if x.startswith("c path ")).split()[1:]
            stats=dict(zip(fields[::2],fields[1::2],strict=True))
            self.assertEqual(lines.count("c proof-ready"),int(p.returncode==20))
            if p.returncode==20:
                route.verify_lrat(src,proof,timeout=15)
                case=dict(n=variables,m=len(rows))
                with proof.open("rb") as stream:
                    check(clauses(src,case),len(rows),stream)
            else:
                self.assertEqual(proof.stat().st_size,0)
                if p.returncode==10:
                    route.verify_model(data,lines)
            return p.returncode,stats

    def test_signed(self):
        for n,k,h in ((6,3,1),(6,3,2),(14,7,3),(22,8,7),(30,14,9)):
            rows = graph(n,k,h)
            for seed in (None,0,1,2):
                result,s=self.run_case(n,k,rows,seed)
                self.assertEqual((result,s["path"]),(20,"prefix-hall"))
                self.assertEqual(tuple(int(s[t]) for t in ("inputs","rank","columns")),(n,k,h))
                self.assertEqual(int(s["proof_steps"]),cost(n,k,h))

    def test_branch_after_peeling(self):
        # The four peeling orders all miss the partition
        # {1,3,5}, {2,4,6}, {7,8}. Exercise bounded branching on both layouts.
        edges = [(1,3),(2,3),(2,4),(3,4),(1,5),(2,5),(3,5),(1,6),
                 (2,6),(4,6),(1,7),(2,7),(5,7),(4,8),(7,8)]
        rows = list(machine(8,4)) + [(-a,-b) for a,b in edges]
        for seed in (None, 188):
            status, stats = self.run_case(8,4,rows,seed)
            self.assertEqual((status, stats["path"], int(stats["columns"])), (20, "prefix-hall", 3))
            self.assertGreater(int(stats["nodes"]), 0)
            self.assertEqual(int(stats["proof_steps"]), cost(8,4,3))

    def test_branch_routing(self):
        # C_(2m+1) needs m+1 cliques despite having independence number m.
        # A disjoint triangle makes the requested count exactly n/2.
        for n in (8, 10, 16, 24):
            k = n//2
            edges = [(i, i%(n-3)+1) for i in range(1, n-2)]
            edges += list(combinations(range(n-2, n+1), 2))
            rows = list(machine(n,k)) + [(-a,-b) for a,b in edges]
            for seed in (None,711):
                status, stats = self.run_case(n,k,rows,seed)
                self.assertEqual((status, stats["path"]), (20, "branch-hall"))
                self.assertEqual(int(stats["columns"]), k-1)
                self.assertGreater(int(stats["rank_roles"]), n)
                self.assertGreater(int(stats["join_steps"]), 0)
                self.assertLess(int(stats["proof_steps"]), 2*cost(n,k,k-1))
            # Opening the cycle removes the obstruction.
            rows.remove((-(n-3),-1))
            selected = list(range(1,n-2,2)) + [n-2]
            self.assertEqual(len(selected),k)
            self.assertTrue(accepts(rows,n,k,selected))
            self.assertNotEqual(self.run_case(n,k,rows,712)[0],20)

    def test_no_commit(self):
        n,k,h=12,5,4
        rows=graph(n,k,h)
        for flag in ("--no-hall","--no-tables","--no-discovery"):
            self.assertNotEqual(self.run_case(n,k,rows,2,(flag,))[1]["path"],"prefix-hall")
        t=n*(k+2)-k*(k-1)//2
        for premise in [(t,), (1,n+1), (-n-1,-n-2), (-n-4,-2,n+1)]:
            self.assertIn(premise,rows)
            changed=[row for row in rows if row!=premise]
            self.assertNotEqual(self.run_case(n,k,changed,11)[1]["path"],"prefix-hall")

    def test_satisfiable_neighbors(self):
        for n,k in [(8,4),(22,10)]:
            rows=graph(n,k,k)
            chosen=list(range(1,k+1))
            self.assertTrue(accepts(rows,n,k,chosen))
            self.assertNotEqual(self.run_case(n,k,rows,9)[0],20)
            rows=graph(n,k,k-1)
            rows.remove((-1,-k))
            self.assertTrue(accepts(rows,n,k,chosen))
            self.assertNotEqual(self.run_case(n,k,rows,4)[0],20)

    def test_small_random_graphs(self):
        rng=Random(187)
        successes=possible=0
        for rep in range(48):
            n,k=9,4
            rows=list(machine(n,k))
            edges={e for e in combinations(range(1,n+1),2) if rng.random() < (rep%8+1)/9}
            rows.extend((-u,-v) for u,v in sorted(edges))
            sat=any(not edges.intersection(combinations(group,2))
                    for group in combinations(range(1,n+1),k))
            status,stats=self.run_case(n,k,rows,rep)
            self.assertFalse(status==(20 if sat else 10))
            possible+=sat
            successes+=stats["path"]=="prefix-hall"
        self.assertGreater(possible,0)
        self.assertGreater(successes,0)
