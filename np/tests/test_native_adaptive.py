"""Adaptive signed selection, live bound truth tables and backend policy."""
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from np.native_sat.rewrite import run
from np.native_sat.route import BINARIES
from np.tests.test_native_chain import expanded, signed_keys
from np.tests.test_native_rewrite import encode, models, pigeon, replay


def palette(n, k):
    rows = [[v*k+i+1 for i in range(k)] for v in range(n)]
    return rows+[[-rows[v][i], -rows[(v+1)%n][i]] for v in range(n) for i in range(k)]


def counts(k, r, w, p, touched):
    # Sum per exchange rather than copying the compiler's closed forms.
    cost = 2*touched
    fresh = 0
    for i in range(p):
        for j in range(i+1, k):
            cost += 8*r+16*w-11
            fresh += 2*r+2*w-1
            if j < k-1:
                cost += 9*w-7
                fresh += w-1
            if i:
                cost += 10*w-8
                fresh += w-1
        paths = (k-i-2)+max(0,k-i-3)
        cost += paths*(6*w-5)
        fresh += paths*(w-1)
    return cost, fresh


@unittest.skipUnless(run.BINARY.is_file(), "build the rewrite tool first")
class Adaptive(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.src = self.root/"input"
        self.i = 0

    def target(self):
        self.i += 1
        return self.root/str(self.i)

    def compile(self, n, rows, passes=0, width=0, seed=None, skip=False):
        self.src.write_bytes(encode(n, rows, seed=seed))
        signed = [list(map(int, line.split()[:-1])) for line in self.src.read_text().splitlines()[1:]]
        path = self.target()
        subprocess.run([run.BINARY, "adaptive", "lrat", self.src, path,
                        str(passes), str(width)], check=True)
        if skip:
            self.assertFalse((path/"stats").exists())
            self.assertFalse((path/"ready").exists())
            return
        d = dict(zip(run.DECISION, map(int,(path/"ready").read_text().split()), strict=True))
        k, r, w, p = (d[x] for x in ("k","r","width","passes"))
        info, mapping = run.metadata(path)
        retained = replay(self, signed, path)
        blocks = [list(map(int, line.split()[:-1])) for line in (path/"blocks").read_text().splitlines()]
        self.assertEqual(list(map(len, blocks)), [r]*k)
        self.assertEqual(set(mapping), {abs(l) for b in blocks for l in b})
        self.assertEqual(len(set(mapping.values())), k*r)
        before = {frozenset(c) for c in signed}
        touched = 0
        for i in range(p):
            for j in range(i+1,k):
                perm = {}
                for x,y in zip(blocks[i],blocks[j],strict=True):
                    perm.update({x:y, -x:-y, y:x, -y:-x})
                self.assertEqual({frozenset(perm.get(l,l) for l in c) for c in signed}, before)
                touched += sum(any(l in perm for l in c) for c in signed)
        self.assertEqual((info["moves"],info["touched"]), (p*k-p*(p+1)//2,touched))
        self.assertEqual(info["clauses"],len(signed)+(k-1)*(3*w-2))
        self.assertEqual((info["additions"],info["variables"]-n),counts(k,r,w,p,touched))
        return d, blocks, mapping, retained

    def test_partial_truth_tables(self):
        for k,r in [(3,3),(4,2)]:
            n = k*r
            rows = [[(i*r+j+1)*(-1 if (i+j)%3 == 1 else 1) for j in range(r)] for i in range(k)]
            for p in range(1,k):
                for w in range(1,r+1):
                    with self.subTest(k=k,p=p,w=w):
                        d, blocks, mapping, live = self.compile(n, rows, p, w)
                        self.assertEqual((d["k"],d["passes"],d["width"]), (k,p,w))
                        remap = {mapping[i]:i for i in range(1,n+1)}
                        for c in live:
                            for l in c:
                                remap.setdefault(abs(l),len(remap)+1)
                        self.assertLessEqual(len(remap), 14)
                        cnf = [[remap[abs(l)]*(1 if l>0 else -1) for l in c] for c in live]
                        actual = {v[:n] for v in models(len(remap),cnf)}
                        expected = set()
                        for v in models(n,rows):
                            keys = [b[:w] for b in signed_keys(blocks,v)]
                            if all(keys[i]<=keys[j] for i in range(p) for j in range(i+1,k)):
                                expected.add(v)
                        self.assertEqual(actual, expected)

    def test_shuffled_palette_and_guard(self):
        for seed in range(3):
            for k in (3,4):
                d, *_ = self.compile(k*5,palette(5,k),seed=seed)
                self.assertEqual((d["slice"],d["k"],d["r"],d["width"],d["multiplicity"]),
                                 (1,k,5,5,5))
            d, *_ = self.compile(*expanded(5,3),seed=seed)
            self.assertEqual((d["width"],d["multiplicity"],d["power"]),(1,1,3))

    def test_invalid_or_small(self):
        for rows in ([[1,2],[3,4]], [[1,2],[3,4],[5,6],[1]], [[1,2],[3,4],[5,6],[1,-1]],
                     [[1,2],[3,4],[5,6],[]], [[1,2],[3,4],[5,6],[2,2]]):
            self.compile(6,rows,skip=True)
        self.compile(6,[[1,2],[3,4],[5,6]]*2,1,1)

    def test_lrat_and_fallback(self):
        if not all(BINARIES[b].exists() for b in ("cadical","kissat","front")):
            self.skipTest("build native backends")
        for n, rows, status in [(15,palette(5,3),"SAT"), (*expanded(5,3),"UNSAT")]:
            self.src.write_bytes(encode(n,rows,seed=5))
            row = run.solve(self.src,self.target(),"adaptive","kissat",passes=1,width=2,screen_ms=2000)
            self.assertEqual((row["stage"],row["backend"],row["status"]),("applied","cadical",status))
            self.assertEqual(row["certificate"],"model" if status=="SAT" else "LRAT")
        self.src.write_bytes(encode(15,palette(5,3)))
        row = run.solve(self.src,self.target(),"adaptive","kissat",screen_ms=1e-6)
        self.assertEqual((row["stage"],row["backend"],row["status"]),("cap","kissat","SAT"))
        self.src.write_bytes(encode(20,pigeon(4)))
        # Separate the routing assertion from process cold-start variance.
        with patch.object(run,"screen",return_value=(2.0,True)):
            row = run.solve(self.src,self.target(),"auto","kissat")
        self.assertEqual((row["stage"],row["status"],row["certificate"]),("front","UNSAT","LRAT"))

    def test_screen_and_overrides(self):
        self.src.write_bytes(b"p cnf 2 128\n"+b"1 2 0\n"*128)
        self.assertEqual(run.screen(self.src),(4.0,True))
        self.src.write_bytes(b"p cnf 3 128\n"+b"1 2 0\n"*128)
        self.assertEqual(run.screen(self.src),(0.15,True))
        self.src.write_bytes(b"p cnf 200000 120001\n")
        self.assertEqual(run.screen(self.src),(0.15,False))
        for opts in (dict(width=-1),dict(passes=257),dict(screen_ms=0),dict(emit_ms=float("nan"))):
            with self.assertRaises(ValueError):
                run.solve(self.src,self.target(),"auto","cadical",**opts)
        with self.assertRaises(ValueError):
            run.solve(self.src,self.target(),"stock","cadical",passes=1)
