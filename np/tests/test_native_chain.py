"""Independent proof replay and projected model checks for signed block ordering."""
from collections import Counter
from itertools import combinations, product
from math import factorial
from pathlib import Path
import subprocess
import tempfile
import unittest

from np.native_sat.bench import checker
from np.native_sat.rewrite import run
from np.native_sat.route import BINARIES
from np.tests.test_native_rewrite import encode, models, pigeon, replay


def expanded(n, k):
    """Choose k of n locations. Each chosen location needs one of k-1 colours."""
    p = [[1+i*n+j for j in range(n)] for i in range(k)]
    active = [k*n+j+1 for j in range(n)]
    colours = [[(k+1)*n+j*(k-1)+h+1 for h in range(k-1)] for j in range(n)]
    rows = list(p)
    for j in range(n):
        rows.extend([-a[j], -b[j]] for a, b in combinations(p, 2))
        rows.extend([-a[j], active[j]] for a in p)
        rows.append([-active[j], *colours[j]])
    for i, j in combinations(range(n), 2):
        rows.extend([-active[i], -active[j], -a, -b]
                    for a, b in zip(colours[i], colours[j], strict=True))
    return 2*k*n, rows


def size(k, r, touched):
    n, d, e = k*(k-1)//2, (k-1)*(k-2)//2, (k-2)**2
    return (n*(24*r-11)+d*(19*r-15)+e*(6*r-5)+2*touched,
            3*r*n+(r-1)*(n+2*d+e))


def signed_keys(rows, bits):
    return tuple(tuple(bits[abs(l)-1] == (l > 0) for l in row) for row in rows)


@unittest.skipUnless(run.BINARY.exists(), "build np.native_sat.rewrite.build first")
class Selection(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.src = self.root/"input"
        self.i = 0

    def next_path(self):
        self.i += 1
        return self.root/str(self.i)

    def check(self, n, rows, mode="chain", skip=False):
        self.src.write_bytes(encode(n, rows))
        path = self.next_path()
        subprocess.run([run.BINARY, mode, "lrat", self.src, path], check=True)
        if skip:
            self.assertFalse((path/"stats").exists())
            return
        info, mapping = run.metadata(path)
        retained = replay(self, rows, path)
        blocks = [list(map(int, line.split()[:-1])) for line in (path/"blocks").read_text().splitlines()]
        k, r = len(blocks), len(blocks[0])
        self.assertEqual(len(mapping), k*r)
        self.assertEqual(len(set(mapping.values())), k*r)
        self.assertEqual(info["moves"], k*(k-1)//2)
        self.assertEqual(info["clauses"], len(rows)+(0 if mode=="relabel" else (k-1)*(3*r-2)))
        self.assertEqual((info["additions"], info["variables"]-n), size(k, r, info["touched"]))
        # Recheck the whole group independently and recompute the total
        # clause images, including clauses setwise fixed by a swap.
        before = {frozenset(c) for c in rows}
        touched = 0
        for a,b in combinations(blocks, 2):
            p = {}
            for x,y in zip(a,b,strict=True):
                p.update({x:y, -x:-y, y:x, -y:-x})
            touched += sum(any(l in p for l in c) for c in rows)
            self.assertEqual(before, {frozenset(p.get(l,l) for l in c) for c in rows})
        self.assertEqual(info["touched"], touched)
        return mapping, retained, blocks

    def truth(self, n, rows, mode="chain"):
        mapping, retained, blocks = self.check(n, rows, mode)
        # Compact only dead proof wires. Keep every live auxiliary for exact
        # enumeration, then project to the original variable coordinates.
        remap = {mapping.get(i,i):i for i in range(1,n+1)}
        for c in retained:
            for l in c:
                remap.setdefault(abs(l), len(remap)+1)
        self.assertLessEqual(len(remap), 15)
        cnf = [[remap[abs(l)]*(1 if l>0 else -1) for l in c] for c in retained]
        projected = {v[:n] for v in models(len(remap), cnf)}
        original = set(models(n, rows))
        ordered = {v for v in original if tuple(sorted(signed_keys(blocks,v))) == signed_keys(blocks,v)}
        self.assertEqual(projected, original if mode=="relabel" else ordered)
        return blocks, original, projected

    def test_equal_keys_and_last_bit(self):
        for k,r in [(2,2),(3,2),(4,2),(3,3)]:
            rows = [[(i*r+j+1)*(-1 if (i+j)%3 == 1 else 1) for j in range(r)] for i in range(k)]
            blocks, original, projected = self.truth(k*r, rows)
            self.assertEqual(len(blocks), k)
            # Stabilizers change orbit size. Repeated rows need no swap.
            histogram = Counter(tuple(sorted(signed_keys(blocks,v))) for v in original)
            self.assertEqual(min(histogram.values()), 1)
            self.assertEqual(len(histogram), len(projected))
        self.truth(9, rows, "lex")
        self.truth(9, rows, "relabel")

    def test_distinct_keys(self):
        rows = [[1,2,3],[4,5,6],[7,8,9]]
        rows += [[-a[j],-b[j]] for a,b in combinations(rows,2) for j in range(3)]
        blocks, original, projected = self.truth(9, rows)
        self.assertEqual((len(original), len(projected)), (factorial(len(blocks)), 1))

    def test_invalid_candidates(self):
        self.check(4, [[1,2], [3,4], [-1], [-3,2]], skip=True)
        self.check(3, [[1,2],[2,3],[1,3]], skip=True)
        self.check(2, [[1,2],[2,1]], skip=True)
        self.check(3, [[1,2],[-1,-2],[3]], skip=True)

    def test_signed_expansion_and_nontrivial_previous_bounds(self):
        n, rows = expanded(5,3)
        for seed in range(3):
            text = encode(n, rows, seed=seed).decode().splitlines()
            signed = [list(map(int, line.split()[:-1])) for line in text[1:]]
            _, _, blocks = self.check(n, signed)
            self.assertEqual((len(blocks),len(blocks[0])), (5,6))

    def test_composed_proofs_and_projection(self):
        for engine in ("cadical","kissat"):
            if not BINARIES[engine].exists() or not checker(engine=="cadical").exists():
                self.skipTest("build pinned solver and checker")
            for n, rows, result in [(20,pigeon(4),"UNSAT"), (*expanded(5,3),"UNSAT"),
                                    (9,[[1,-2,3],[4,5,-6],[-7,-8,9]],"SAT")]:
                self.src.write_bytes(encode(n, rows))
                for mode in ("chain","relabel","lex"):
                    row = run.solve(self.src, self.next_path(), mode, engine, cap_ms=2000)
                    self.assertEqual((row["stage"],row["status"]), ("applied",result))

    def test_tampering_is_detected(self):
        rows = [[1,2],[3,4],[5,6]]
        self.check(6, rows)
        path = self.root/"1"
        lines = (path/"prefix").read_text().splitlines()
        # Drop all the arguments of a transitive RUP step.
        idx = next(i for i in range(len(lines)-1,-1,-1)
                   if " d " not in lines[i] and len(lines[i].split(" 0 ")[1].split())>=5)
        lines[idx] = lines[idx].split(" 0 ")[0]+" 0 0"
        (path/"prefix").write_text("\n".join(lines)+"\n")
        with self.assertRaises((AssertionError, IndexError)):
            replay(self, rows, path)
