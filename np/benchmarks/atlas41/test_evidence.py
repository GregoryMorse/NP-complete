"""Audit paired decisions, re-encoded inputs and all distinct proof digests."""
from collections import Counter
import json
from pathlib import Path
import unittest

from .run import OLD, NEW, CONTROL, CHECKER, sha, sha256, synthetic, sinz, encode, FAMILIES

HERE = Path(__file__).parent
LOCK = HERE.parent/"atlas40/graphs40.json"
SPARSE = "6c7432ce2bfd3ed75765ca4af33d6d6309e207165ecd69bfcb2f4d99380f2766"


class FoldEvidence(unittest.TestCase):
    def setUp(self):
        self.base = json.loads((HERE/"results41.json").read_bytes())
        self.follow = json.loads((HERE/"sparse41.json").read_bytes())
        self.original = json.loads(LOCK.read_bytes())["instances"]

    def test_sinz(self):
        self.assertEqual(self.base["manifest"],sha(LOCK))
        for i,(c,v) in enumerate(zip(self.original,self.base["sinz"],strict=True)):
            seed,n,edges = synthetic(FAMILIES[i//8],(i//2)%4)
            self.assertEqual((seed,n),(c["seed"],c["vertices"]))
            for k in ("seed","vertices","edges","best","k","result","family"):
                self.assertEqual(c[k],v[k])
            size,rows = sinz(n,c["k"],edges,True,True)
            self.assertEqual((v["n"],v["m"]),(size,len(rows)))
            self.assertEqual(sha256(encode(size,rows,seed)).hexdigest(),v["sha256"])

    def test_scores(self):
        d,e = self.base,self.follow
        self.assertEqual((d["prior"],d["front"],e["front"]),(OLD,NEW,SPARSE))
        self.assertEqual(e["baseline"],sha(HERE/"results41.json"))
        cases = {c["gbd"]:c for c in self.original+d["sinz"]}
        zc = json.loads((HERE.parent/"atlas36/audit.json").read_bytes())["a917b02a"]["gbd"]
        cases[zc] = {"result":"unsat"}
        for data,arms,keys in ((d,("34","35"),cases),(e,("351",),[c["gbd"] for c in d["sinz"]])):
            self.assertEqual((data["controller"],data["checker"]),(CONTROL,CHECKER))
            self.assertEqual(Counter((r["arm"],r["gbd"]) for r in data["trials"]),
                             Counter((a,g) for a in arms for g in keys))
            seen = set()
            for row in data["trials"]:
                key = row["gbd"]
                if row["status"]=="UNSAT":
                    self.assertEqual(cases[key]["result"],"unsat")
                    self.assertGreater(row["check_seconds"],0)
                    trace = data["replay"][row["sha256"]]
                    self.assertEqual(trace["gbd"],key)
                    self.assertEqual(sum(trace[k] for k in ("pure","rat","rup")),row["steps"])
                    seen.add(row["sha256"])
                else:
                    self.assertIn(row["status"],("TIMEOUT","UNKNOWN"))
                    self.assertNotIn("sha256",row)
                self.assertFalse(row["grants"])
            self.assertEqual(seen,set(data["replay"]))
        proofs = d["replay"] | e["replay"]
        self.assertEqual(len(proofs),72)
        self.assertEqual(sum(r[k] for r in proofs.values() for k in ("pure","rat","rup")),3730471)
        def decisions(arm,key):
            return {r["gbd"] for r in d["trials"]+e["trials"]
                    if r["arm"]==arm and r["status"]=="UNSAT" and r["gbd"].startswith(key)}
        for key,arms,counts in (("local",("34","35"),[30,32]),("sinz",("34","35","351"),[2,22,32])):
            hits = [decisions(a,key) for a in arms]
            self.assertEqual(list(map(len,hits)),counts)
            self.assertTrue(all(a < b for a,b in zip(hits,hits[1:])))

    def test_direct_and_dual(self):
        d = self.base
        lines = {r["inputs"]:r for r in d["direct"] if r["code"]==20}
        for n,h,total in [(21,7,2062),(36,9,4399),(55,11,8056),(78,13,13329)]:
            x = lines[n]
            self.assertEqual((x["columns"],x["rank_fold"],x["rank_roles"],x["join_steps"],
                              x["proof_steps"]),(h,2,2*n,0,total))
            self.assertIn(x["sha256"],d["replay"])
        self.assertEqual([r["code"] for r in d["direct"] if r["gbd"].startswith("a917b02a")],[0])
        z = d["zc"]
        w,b = z["weight"],z["max_clique_weight"]
        self.assertGreater(w,67*b)
        self.assertEqual(z["maximal"],1004)
        for i,r in enumerate(z["bounds"],1):
            self.assertEqual((r["d"],r["minimum"],r["allowed"]),(i,(i*w+b-1)//b,i*67-1))
            j = r["min_negative_depth"]
            self.assertGreater(i*(w-(j-1)*z["peak"]),r["allowed"]*b)
            self.assertLessEqual(i*(w-j*z["peak"]),r["allowed"]*b)
