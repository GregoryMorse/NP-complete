from itertools import combinations, permutations
import hashlib
import io
import json
from pathlib import Path
import tempfile
import unittest
from random import Random

from np.preprocessing.double_matching import recover
from np.research.neon.cfi_cells import analyze, perfect
from np.research.neon.cfi_hall import close, deficit, quotient, verify
from np.research.neon import cfi_affine, cfi_check, cfi_lrat
from np.research.neon.cfi_support import binary_scc, bits, inspect, load_cnf, pair_pass, prune


def masks(n,edges):
    excl = [0]*n
    for a,b in edges:
        excl[a] |= 1<<b
        excl[b] |= 1<<a
    return excl


def models(n,rows,edges,alive):
    return {m for m in range(1<<n) if not m & ~alive and all(m&r for r in rows)
            and not any(m & (1<<a) and m & (1<<b) for a,b in edges)}


class Support(unittest.TestCase):
    def test_archived_evidence(self):
        root = Path(__file__).parent
        def artifact(name):
            return json.loads((root/("cfi_"+name+".json")).read_bytes())
        def digest(name):
            return hashlib.sha256((root/name).read_bytes()).hexdigest()
        for name in ("support","cells","hall","residual","lrat"):
            self.assertEqual(artifact(name)["script_sha256"],digest("cfi_"+name+".py"))
        raw = artifact("support")
        self.assertEqual(raw["input"]["sha256"],cfi_check.INPUT)
        self.assertEqual(raw["distinct_exclusions"],15027200)
        self.assertEqual(raw["rounds"][0]["new_pair_exclusions"],0)
        self.assertEqual(raw["rounds"][0]["alive"],8192)
        hall = artifact("hall")
        self.assertEqual([x["cells"] for x in hall["rounds"]],[4096,1664,352,256])
        res = artifact("residual")
        self.assertEqual(res["certificate_sha256"],digest("cfi_hall.json"))
        self.assertEqual(res["binary_original"],33536)
        self.assertEqual(res["cells"],[[i,j] for i,r in enumerate(hall["live"]) for j in bits(r)])
        self.assertEqual(len(set(abs(l) for pair in res["aliases"] for l in pair)),512)
        repeated = inspect(res["coverage"],res["excludes"],32)
        self.assertEqual(repeated["stop"],"empty row")
        self.assertEqual(repeated["rounds"][0]["new_pair_exclusions"],7552)
        self.assertEqual(repeated["rounds"][1]["unary_deletions"],[16,24,44,76,60])
        affine = artifact("affine")
        self.assertEqual(affine["residual_sha256"],digest("cfi_residual.json"))
        self.assertEqual(affine["core"],list(map(list,cfi_affine.contradiction(res))))
        self.assertTrue(cfi_affine.verify(res,affine["core"]))
        self.assertFalse(cfi_affine.verify(res,affine["core"][:-1]))
        bench = artifact("bench")
        self.assertEqual(bench["driver_sha256"],digest("cfi_bench.py"))
        self.assertEqual(bench["proof_sha256"],artifact("lrat")["proof_sha256"])
        self.assertEqual(bench["proof_sha256"],cfi_check.TRACE)
        self.assertEqual(digest("cfi_original.lrat.xz"),cfi_check.ARCHIVE)
        self.assertTrue(bench["bad_trace_rejected"])
        for trial in bench["repeats"]:
            self.assertEqual(trial["generate"]["exit"],20)
            self.assertIn("c VERIFIED",trial["replay"]["stdout"])

    def test_small_proof_tree(self):
        long = [(1,2,3,4),(5,6,7,8),(1,2,5,6),(3,4,7,8)]
        all_pairs = [(-a,-b) for a,b in combinations(range(1,9),2) if (a-1)//2!=(b-1)//2]
        clauses = long+all_pairs
        cells,rows,allowed = cfi_lrat.relation(recover(8,clauses))
        proof,_,_ = cfi_lrat.plan(rows,allowed)
        with tempfile.TemporaryDirectory() as d:
            src = Path(d)/"input.cnf"
            src.write_text("p cnf 8 28\n"+"".join(" ".join(map(str,c))+" 0\n" for c in clauses))
            count,ids,row_ids = cfi_lrat.reasons(src,cells,rows)
            stream = io.BytesIO()
            cfi_lrat.compile_lrat(proof,cells,rows,count,ids,row_ids,stream)
        for line in stream.getvalue().splitlines():
            idx,*data = map(int,line.split())
            goal = data[:data.index(0)]
            fixed = {-l for l in goal}
            for h in data[len(goal)+1:-1]:
                row = clauses[h-1]
                self.assertFalse(fixed.intersection(row))
                rest = [l for l in row if -l not in fixed]
                self.assertLessEqual(len(rest),1)
                if rest:
                    fixed.add(rest[0])
            self.assertEqual(rest,[])
            self.assertEqual(idx,len(clauses)+1)
            clauses.append(tuple(goal))
        self.assertEqual(clauses[-1],())
        sat = long + [(-a,-b) for row in long for a in row[:2] for b in row[2:]]
        _,rows,allowed = cfi_lrat.relation(recover(8,sat))
        with self.assertRaises(RuntimeError):
            cfi_lrat.plan(rows,allowed)

    def test_signed_input(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d)/"input"
            path.write_bytes(b"c signed\np cnf 4 3\n-1 2\n3 0 1 -4 0\n-2 -4 0\n")
            rows,e,meta = load_cnf(path)
            self.assertEqual((rows,e,meta["binary_clauses"]),([7],[8,8,0,3],2))
            path.write_bytes(b"p cnf 3 2\n1 2 3 0\n1 -2 0\n")
            with self.assertRaises(ValueError):
                load_cnf(path)

    def test_unary_cascade(self):
        r = inspect([1,6,24],masks(5,[(0,1),(2,3)]),8)
        self.assertEqual(r["rounds"][0]["unary_deletions"],[1,1])
        self.assertEqual(r["rounds"][0]["alive"],3)

    def test_pair_conflict_and_scc(self):
        e = masks(5,[(0,2),(0,3),(1,4)])
        self.assertEqual(pair_pass(31,[28],e),1)
        self.assertTrue(e[0]&2 and e[1]&1)
        # One implication direction forces a value. Both directions refute.
        cross = [(0,2),(0,3),(1,2),(1,3)]
        for n in (2,3,4):
            self.assertEqual(binary_scc(15,[3,12],masks(4,cross[:n]))["contradiction"],n==4)

    def test_differential(self):
        rng = Random(129)
        for _ in range(400):
            n = rng.randrange(1,9)
            allvars = (1<<n)-1
            rows = [rng.randrange(1,1<<n) for _ in range(rng.randrange(1,8))]
            edges = [(x,y) for x in range(n) for y in range(x,n) if rng.random()<.25]
            e = masks(n,edges)
            initial = models(n,rows,edges,allvars)
            alive,_,conflict = prune(allvars,rows,e)
            self.assertEqual(models(n,rows,edges,alive),initial)
            if conflict:
                self.assertFalse(initial)
                continue
            short = [r for r in rows if (r&alive).bit_count()<=2]
            self.assertEqual(binary_scc(alive,rows,e)["contradiction"],not models(n,short,edges,alive))
            expected = [(a,b) for a,b in combinations(bits(alive),2) if not e[a] & (1<<b)
                        and any(all((a,y) in edges or (y,a) in edges or
                                    (b,y) in edges or (y,b) in edges
                                    for y in bits(r & alive)) for r in rows)]
            self.assertEqual(pair_pass(alive,rows,e),len(expected))
            self.assertEqual(e,masks(n,edges+expected))
            self.assertEqual(models(n,rows,edges+expected,alive),initial)

    def test_matching(self):
        rng = Random(301)
        for k in range(1,7):
            for _ in range(100):
                ds = [rng.randrange(1<<k) for i in range(k)]
                self.assertEqual(perfect(ds),any(all(ds[i] & (1<<j) for i,j in enumerate(p))
                                                 for p in permutations(range(k))))
                w = deficit(ds)
                self.assertEqual(not w,perfect(ds))
                if w:
                    neighbors = set().union(*(set(bits(ds[i])) for i in bits(w)))
                    self.assertLess(len(neighbors),w.bit_count())
        long = [(1,2,3,4),(5,6,7,8),(1,2,5,6),(3,4,7,8)]
        exclusions = [(-a,-b) for row in long for a in row[:2] for b in row[2:]]
        for k in range(5):
            extra = [(-1,-7),(-1,-8),(-2,-7),(-2,-8)][:k]
            out = analyze(recover(8,long+exclusions+extra))
            self.assertEqual(out["first_matching_exclusions"],k)
            self.assertEqual(out["failed_matching"],2 if k==4 else 0)
            graph = recover(8,long+exclusions+extra)
            if 0<k<4:
                with self.assertRaises(ValueError):
                    quotient(graph)
            else:
                support = quotient(graph)
                history,live = close(support)
                self.assertEqual(verify(support,history),live)
                self.assertEqual(live,[2,1] if k else [3,3])
                if k:
                    history[0]["remove"][0][1] = 1 << (history[0]["remove"][0][0]//2)
                    with self.assertRaises(ValueError):
                        verify(support,history)
