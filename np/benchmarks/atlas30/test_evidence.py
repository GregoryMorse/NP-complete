"""Offline replay of the bounded-width semantics and the recorded evaluation."""
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path
import unittest

from np.benchmarks.atlas25.strict import check
from np.native_sat.bucket import solve
from np.native_sat.separators import bags, components, graph, nested, NoSeparator, separator
from np.native_sat.separators import best_order, cost, degree_order
from .exercise import cubic_grid, grid, tiny, truth

HERE = Path(__file__).parent
LOCK = {
    "baseline": "90c964b00373c352ccd83a90880278c94a84bde77ad1f1dc6935ca71cfc96428",
    "symmetry": "57055e0987be783fd3d718889b7a31f05aa793b4e7e0c9c963fd581d57dea2a8",
    "retired": "f33817b897da8ab7c6dee4bc07ac0b9f05f10926a61238ac4186b6fc30aadecf",
    "verified": "dd6d42a68d113b897a397c941cd97b42d4e79390e5fdaf52440ce9dc7ea35f37",
    "exercise": "563eea95d7ea387f550697d339c49866b545289fc76dd7a5029b144433729c6d",
}


def read(tag):
    data = (HERE/(tag+".json")).read_bytes()
    if sha256(data).hexdigest()!=LOCK[tag]:
        raise ValueError(f"{tag} archive drift")
    return json.loads(data)


class Reference(unittest.TestCase):
    def test_decisions_witnesses_and_rup(self):
        for n,rows in tiny():
            sat = truth(n,rows)
            for incidence in (False,True):
                proof = StringIO()
                model = solve(n,rows,incidence=incidence,proof=proof)
                self.assertEqual(model is not None,sat,(n,rows))
                lines = proof.getvalue().splitlines()
                if sat:
                    self.assertFalse(lines)
                    self.assertEqual(list(map(abs,model)),list(range(1,n+1)))
                    self.assertTrue(all(set(c).intersection(model) for c in rows))
                elif () in rows:
                    self.assertEqual(lines,[f"{len(rows)+1} 0 {rows.index(())+1} 0"])
                else:
                    self.assertEqual(check(rows,lines)["rup"],len(lines))

    def test_bad_order_and_boundary(self):
        for order in ([2],[1,1],[2,3],[],[1,2,3]):
            with self.assertRaises(ValueError):
                solve(2,[(1,-2)],order)
        with self.assertRaises(ValueError):
            solve(1,[(2,)])
        n = 12
        # A long clause is a star in the incidence graph but a primal clique.
        rows = [tuple(range(1,n+1))]
        with self.assertRaises(NoSeparator):
            nested(n,rows)
        inc = nested(n,rows,incidence=True)
        self.assertEqual(max(map(len,bags(n,rows,inc))),n-1)

    def test_balanced_middle_band(self):
        # A planar wheel has a median wider than sqrt(N) no matter which
        # rim vertex is chosen. Removing the hub alone leaves the rim intact.
        n = 50
        rows = [(n,i) for i in range(1,n)]+[(i,i%(n-1)+1) for i in range(1,n)]
        adj = graph(n,rows,False)
        cut = separator(adj,set(adj))
        self.assertTrue(all(2*len(c)<=n for c in components(adj,set(adj)-cut)))
        self.assertLess(len(cut),10)
        self.assertEqual(sorted(nested(n,rows)),list(range(1,n+1)))


class Evidence(unittest.TestCase):
    def test_retired(self):
        result = read("verified")
        self.assertEqual(result["front"],read("exercise")["front"])
        base = read("baseline")
        pins = json.loads((HERE.parent/"atlas29/freeze.json").read_bytes())["binaries"]
        self.assertEqual(pins["27"],base["binaries"]["27"])
        self.assertEqual(pins["lrat"],result["checker"])
        inputs = json.loads((HERE.parent/"atlas29/inputs0.json").read_bytes())["instances"]
        expected = {"ff5170c6":("graph",5148),"189e5991":("activation-hall",516745),
                    "0a11a3dc":("support",38938),"b400f236":("binary-hall",2455)}
        self.assertEqual(set(result["cases"]),set(expected))
        for key,(path,steps) in expected.items():
            first = base["cases"][key]
            self.assertEqual(first["raw"]["status"],"UNKNOWN")
            c, = [c for c in inputs if c["gbd"].startswith(key)]
            hashes = set()
            for group in (read("retired"),result):
                record = group["cases"][key]
                self.assertEqual(record["input"],c["sha256"])
                self.assertEqual(len(record["trials"]),3)
                for t in record["trials"]:
                    self.assertEqual((t["status"],t["certificate"]),("UNSAT","LRAT"))
                    hashes.add(t["proof_sha256"])
                    self.assertGreater(t["check_seconds"],0)
                    stage, = t["stages"]
                    self.assertEqual(stage["engine"],"front")
                    self.assertEqual(stage["stats"]["path"],path)
                    self.assertEqual(stage["stats"]["proof_steps"],steps)
                if key in ("189e5991","b400f236"):
                    self.assertEqual(sum(record["strict"].values()),steps)
            self.assertEqual(len(hashes),1)
        self.assertEqual([(t["mode"],t["stage"],t["status"]) for t in read("symmetry")],
                         [("adaptive","applied","TIMEOUT"),("chain","applied","TIMEOUT")])
        k = 20
        d = k-1
        self.assertEqual((k+1)*((11*d**3-6*d**2-2*d)//3)+k*k+k+d*(k*d//2),516745)

    def test_grid_and_controls(self):
        data = read("exercise")
        counts = data["summary"]
        self.assertEqual(counts["truth"],2*len(list(tiny())))
        self.assertEqual(counts["20"],counts["strict_only"]+counts["lrat_check"])
        self.assertGreater(counts["normalized"],0)
        self.assertEqual(len(data["grid"]),32)
        for t in data["grid"]:
            self.assertEqual(t["proof_steps"]>0,t["defect"])
            self.assertLessEqual(t["proof_steps"],t["cells"])
            if t["mode"]=="nested":
                n = t["side"]**2
                rows = grid(t["side"],t["defect"])
                widths = list(map(len,bags(n,rows,nested(n,rows))))
                self.assertEqual((t["induced"],t["cells"]),(max(widths),sum(1<<d for d in widths)))
        self.assertEqual(len(data["cubic"]),30)
        for t in data["cubic"]:
            n,rows = cubic_grid(t["side"],t["defect"])
            self.assertTrue(all(len(c)==3 for c in rows))
            plan = degree_order(n,rows) if t["mode"]=="degree" else nested(n,rows,t["mode"]=="incidence")
            width, cells = cost(n,rows,plan)
            if t["path"]=="width-limit":
                self.assertTrue(width>20 or cells>4_000_000)
                self.assertEqual(t["proof_steps"],0)
            else:
                self.assertEqual((t["induced"],t["cells"]),(width,cells))
                self.assertEqual(t["proof_steps"]>0,t["defect"])
            self.assertLessEqual(cost(n,rows,best_order(n,rows,t["mode"]=="incidence")),(width,cells))
        self.assertEqual(len(data["controls"]),34)
        for name,_,drop,path in data["controls"]:
            self.assertEqual(path==("graph" if name=="parity" else name),not drop)


if __name__=="__main__":
    unittest.main()
