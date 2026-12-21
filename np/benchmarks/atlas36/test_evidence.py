"""Local checks for archived evidence, small exact encodings and negative controls."""
import io
from itertools import combinations, product
import json
from pathlib import Path
from random import Random
import shutil
import subprocess
import tempfile
import unittest

from . import audit
from .certificates import schedule
from .run import ARMS, INPUTS, PRIOR, check, sha

HERE = Path(__file__).parent


def total(replay):
    return sum(replay[name] for name in ("rup","rat","pure"))


class Evidence(unittest.TestCase):
    def test_paired(self):
        manifest = {c["gbd"]:c for c in json.loads(INPUTS.read_bytes())["instances"]}
        self.assertEqual(len(manifest),29)
        for folder in (HERE/"initial",HERE):
            data = json.loads((folder/"regression.json").read_bytes())
            self.assertEqual(data["inputs"],sha(INPUTS))
            self.assertEqual(data["prior"],PRIOR)
            cases = data["trials"]
            self.assertEqual(len(cases),261)
            ids = {(r["gbd"],r["arm"],r["repeat"]) for r in cases}
            self.assertEqual(ids,set(product(manifest,ARMS,range(3))))
            for i in range(3):
                solved = {arm:{r["gbd"][:8] for r in cases if r["arm"]==arm and
                               r["repeat"]==i and r["status"]=="UNSAT"} for arm in ARMS}
                self.assertEqual(solved["31"],solved["32-off"])
                self.assertEqual(solved["32"],solved["31"]|{"23c4e178"})
                self.assertEqual(len(solved["31"]),15)
            self.assertEqual([r["gbd"][:8] for r in cases if r["grants"]],["23c4e178"]*3)
            seen = {}
            for r in cases:
                if r["grants"]:
                    self.assertEqual((r["arm"],r["status"],r["grants"]),
                                     ("32","UNSAT",["proof_extension"]))
                if r["status"]!="UNSAT":
                    self.assertIn(r["status"],("UNKNOWN","TIMEOUT"))
                    continue
                g = r["gbd"]
                self.assertEqual(manifest[g]["result"],"unsat")
                self.assertEqual(r["marker"],int(r["arm"]!="31"))
                self.assertEqual(seen.setdefault(g,r["sha256"]),r["sha256"])
                replay = data["replay"][r["sha256"]]
                self.assertEqual((replay["gbd"],total(replay)),(g,r["steps"]))
            self.assertEqual(set(seen.values()),set(data["replay"]))
            self.assertEqual(len(seen),16)
            certificates = json.loads((folder/"certificates.json").read_bytes())
            self.assertEqual(certificates["audit"],sha(HERE/"audit.json"))
            for k in ("front","checker"):
                self.assertEqual(data[k],certificates[k])
            self.assertEqual(len(certificates["sensitivity"]),6)
            for r in certificates["sensitivity"]:
                self.assertEqual(r["status"],"UNSAT" if r["proof_ms"] else "TIMEOUT")
                self.assertEqual(r["extended"],bool(r["proof_ms"]))
                if r["status"]=="UNSAT":
                    self.assertEqual(r["sha256"],seen[r["gbd"]])
            self.assertEqual({r["gbd"][:8] for r in certificates["ranks"]},
                             {"4a8285a5","6c52aca5","dd5fc8da"})
            for r in certificates["ranks"]:
                self.assertEqual(total(r["replay"]),r["hall"]+r["prefix"])

    def test_layout_and_witnesses(self):
        manifest = {c["gbd"]:c for c in json.loads(INPUTS.read_bytes())["instances"]}
        witnesses = json.loads((HERE/"audit.json").read_bytes())
        self.assertEqual(set(witnesses),audit.GRAPHS.keys()|audit.COVERS.keys())
        for key,row in witnesses.items():
            case = manifest[row["gbd"]]
            self.assertEqual(case["sha256"],row["sha256"])
            if key in audit.GRAPHS:
                n,k = audit.GRAPHS[key]
                self.assertEqual(row["edges"]+sum(1 for _ in audit.machine(n,k)),case["m"])
                if "partition" in row["witness"]:
                    schedule(n,k,row["witness"]["partition"])
                    self.assertLess(row["partition_size"],k)
                else:
                    self.assertGreater(sum(row["witness"]["weights"]),(k-1)*row["max_clique_weight"])
            else:
                self.assertEqual((row["inputs"],row["cap"],row["width"]),audit.COVERS[key])
                self.assertEqual(row["gates"]+row["inputs"],case["n"])

    def test_refuse_bad_certificates(self):
        adj = {1:{2},2:{1},3:set()}
        groups = audit.maximal(adj)
        self.assertEqual(sorted(sorted(v) for v in groups),[[1,2],[3]])
        for fault in ({"partition":[[1,3],[2]]},{"partition":[[1,2]]},
                      {"weights":[0,0,0]},{"weights":[50,50,1]}):
            with self.assertRaises(ValueError):
                audit.certify(adj, groups, 3, fault)
        with self.assertRaises(ValueError):
            audit.graph(list(audit.machine(6,3))[1:],6,3)

    def test_boolean_projection(self):
        # Inputs 1..3. The cap excludes two true inputs. OR and AND
        # on the first two bits are followed by two negative root tests.
        rows = [(1,2,3),(4,-1),(4,-2),(5,-1,-2),(6,-3),(-4,-6),(-5,-4)]
        self.assertEqual(audit.cardinality(rows,6,3,1,3)["tests"],2)
        for changed in (rows[:-1],rows+[(-4,1)],rows+[(4,-4)]):
            with self.assertRaises(ValueError):
                audit.cardinality(changed,6,3,1,3)

    @unittest.skipUnless(shutil.which("g++"),"g++ required for C++ replay")
    def test_prefix(self):
        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            exe = tmp/"prefix.exe"
            native = HERE.parents[1]/"native_sat"
            subprocess.run(["g++","-std=c++17","-I",native,HERE/"prefix.cpp",
                            native/"dense_hall.cpp","-o",exe],check=True)
            for n,k,h in ((6,3,2),(22,8,7),(30,14,9),(14,7,3)):
                groups = [list(range(g+1,n+1,h)) for g in range(h)]
                edges = [(-a,-b) for group in groups for a,b in combinations(group,2)]
                for missing in (True,False):
                    rows = list(audit.machine(n,k))+(edges[1:] if missing else edges)
                    Random(n).shuffle(rows)
                    v = max(max(row) for row in rows)
                    src, proof = tmp/"problem.cnf", tmp/f"result{n}.lrat"
                    src.write_text(f"p cnf {v} {len(rows)}\n"+"".join(
                        " ".join(map(str,row))+" 0\n" for row in rows))
                    result = subprocess.run([exe,src,proof],text=True,capture_output=True,
                                            input=schedule(n,k,groups))
                    if missing:
                        self.assertNotEqual(result.returncode,0)
                        self.assertFalse(proof.exists())
                    else:
                        self.assertEqual(result.returncode,0,result.stderr)
                        raw = proof.read_bytes()
                        self.assertGreater(check(iter(rows),len(rows),io.BytesIO(raw))["rat"],0)
                        with self.assertRaises(ValueError):
                            check(iter(rows),len(rows),io.BytesIO(raw.rsplit(b"\n",2)[0]))
