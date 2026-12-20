"""Audit the archived release comparison without executing native binaries."""
from copy import deepcopy
import unittest

from . import report as r
from .verify_model import check
from .closure import close, labels


class PanelTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases, cls.plan, cls.by = r.checked()

    def test_model_checker(self):
        data = b"c split and joined clauses\np cnf 9 2\n1 -2\n0 9 0\n"
        case = dict(n=9, m=2, sha256=r.sha256(data).hexdigest())
        self.assertEqual(check(data, case, "0301"), 2)
        for bits in ("0201", "0300", "03", "0303"):
            with self.assertRaises(ValueError):
                check(data, case, bits)
        with self.assertRaises(ValueError):
            check(data+b" ", case, "0301")

    def test_hash_chain(self):
        receipts = r.read("receipts")
        expected = {"freeze.json", "diagnostic.json", "visits.json", "closure.json",
                    *(f"{name}{s}.json" for s in (0,1)
                      for name in ("measurements","inputs","replay","cutoff"))}
        self.assertEqual(set(receipts), expected)
        for name, value in receipts.items():
            self.assertEqual(r.digest(r.HERE/name), value)

    def test_draw(self):
        self.assertEqual(len(self.by), 357)
        self.assertEqual(len({c["family"] for c in self.cases[:32]}), 24)
        self.assertEqual(len({c["isohash"] for c in self.cases[:47]}), 47)
        self.assertEqual(sum(c["result"] == "unknown" for c in self.cases[47:]), 3)
        self.assertEqual(len(r.read("retired")), 471)

    def test_report_and_diagnostic_separation(self):
        report = r.score(self.cases, self.plan, self.by)
        self.assertEqual(report, (r.HERE/"RESULTS.md").read_text(encoding="utf-8"))
        scored, other = report.split("## Diagnostic")
        for c in self.cases[47:]:
            self.assertNotIn(c["gbd"][:8], scored)
            self.assertIn(c["gbd"][:8], other)

    def test_corruption(self):
        rows = list(self.by.values())
        for corrupt in (rows[:-1], [*rows, rows[0]]):
            with self.assertRaises(ValueError):
                r.validate(self.cases, self.plan, corrupt)
        i = next(i for i,t in enumerate(rows) if t["status"] == "UNSAT" and t["index"] < 47)
        for key, bad in (("engine","other"), ("certificate","model"), ("seconds",60.1),
                         ("proof_sha256","invalid"), ("trace_bytes",0), ("check_seconds",-1),
                         ("status","SAT"), ("cpu",0), ("gbd","wrong")):
            corrupt = rows.copy()
            corrupt[i] = dict(rows[i], **{key:bad})
            with self.subTest(field=key), self.assertRaises(ValueError):
                r.validate(self.cases, self.plan, corrupt)
        corrupt = deepcopy(rows)
        corrupt[i]["stages"][-1]["proof_mode"] = "other"
        with self.assertRaises(ValueError):
            r.validate(self.cases, self.plan, corrupt)

    def test_paired_outcomes(self):
        for ids, expected in ((range(32), ((0,0),(3,0),(2,0),(2,1))),
                              (range(32,47), ((6,1),(8,0),(8,0),(7,0)))):
            for right, pair in zip(("25-cadical",*r.ENGINES),expected,strict=True):
                left = "27-"+right.split("-")[-1]
                counts = r.pairs(self.by,left,right,ids)
                self.assertEqual((counts[True,False],counts[False,True]),pair)
        for shard in (0,1):
            data = r.read(f"cutoff{shard}")
            self.assertEqual(data["measurements"], r.digest(r.HERE/f"measurements{shard}.json"))
            self.assertEqual(data["seconds"],90)
            for t in data["trials"]:
                self.assertTrue(r.won(t))
                self.assertEqual(t["gbd"],self.cases[(21,42)[shard]]["gbd"])
                if not shard:
                    self.assertEqual(t["proof_sha256"],self.by["ae",21]["proof_sha256"])

    def test_unscored_controls(self):
        diag, visits = r.read("diagnostic"), r.read("visits")
        for a,i in ((diag,49),(visits,48)):
            self.assertEqual(self.cases[i]["result"], "unknown")
            self.assertEqual(self.cases[i]["sha256"], a["input"])
            self.assertFalse(any(r.won(self.by[arm,i]) for arm in r.ARMS))
        self.assertEqual(diag["control"]["status"],"UNKNOWN")
        self.assertTrue(diag["strict_rejected"] and diag["lrat_rejected"])
        self.assertEqual(len({t["proof_sha256"] for t in diag["trials"]}),1)
        self.assertEqual(len(diag["trials"]),3)
        for t in diag["trials"]:
            self.assertEqual(t["certificate"],"LRAT")
            s = t["stages"][0]["stats"]
            self.assertEqual((s["horizon"], s["payments"], s["transport_bound"]),(42,43,44))
            self.assertEqual(s["proof_steps"],sum(diag["strict"].values()))
        self.assertEqual(visits["trial"]["certificate"], "model")
        self.assertEqual(visits["replay"]["status"], "SAT")
        self.assertGreater(visits["trial"]["stages"][0]["stats"]["nodes"],500_000)
        data = r.read("closure")
        self.assertEqual(data["inputs"],r.digest(r.HERE/"inputs1.json"))
        for rec in r.read("replay1")["records"]:
            if "potential" not in rec:
                continue
            p = rec["potential"]
            result = data["records"][rec["gbd"]]
            self.assertEqual((p["bound"],max(p["goals"])),(result["bound"],result["horizon"]))
            expected = {43:"excluded",48:"budget",49:"excluded",50:"excluded"}
            self.assertEqual(result["status"],expected.get(rec["index"],"reachable"))
            if result["status"] == "excluded":
                self.assertEqual(result["states"],sum(result["by_depth"]))

    def test_relaxed_closure_against_exact_reachability(self):
        from itertools import permutations
        # A three-token permutation system with two controls and a cycle.
        edges = {0:[(1,(1,0,2),0), (0,(0,1,2),1)], 1:[(0,(2,0,1),2)]}
        costs = labels(edges, 0, [0,1,2], 3)
        for where in permutations(range(3)):
            start = (0,where)
            reachable = {start}
            for h in range(7):
                status = close(edges,start,0,costs,h,100)["status"]
                self.assertEqual(status,"reachable" if (0,(0,1,2)) in reachable else "excluded")
                reachable |= {(d,tuple(pos[j] for j in v)) for c,v in reachable for d,pos,_ in edges[c]}
        self.assertEqual(close(edges,(1,(1,2,0)),0,costs,1,0)["status"],"budget")

    def test_replay(self):
        for shard in (0,1):
            data = r.read(f"replay{shard}")
            self.assertEqual(data["measurements"], r.digest(r.HERE/f"measurements{shard}.json"))
            if shard:
                self.assertEqual(data["middle"], r.read("../atlas27/results")["front"])
            observed = {rec["index"]:rec for rec in data["records"]}
            self.assertEqual(len(data["records"]), len(observed))
            expected = set()
            for i in self.plan["shards"][shard]:
                answers = [self.by[arm,i] for arm in r.ARMS if r.won(self.by[arm,i])]
                front = [t for t in answers if t["arm"].startswith("27-") and t["engine"] == "front"]
                if not front and not shard:
                    continue
                expected.add(i)
                case, rec = self.cases[i], observed[i]
                self.assertEqual(rec["gbd"], case["gbd"])
                statuses = {t["status"] for t in answers}
                for version in (["26"] if shard else []) + (["27"] if front else []):
                    item = rec[version]
                    if item["status"] == "UNKNOWN":
                        self.assertEqual(version, "26")
                        continue
                    statuses.add(item["status"])
                    if item["status"] == "SAT":
                        bits = bytes.fromhex(item["assignment_le"])
                        self.assertEqual(len(bits), (case["n"]+7)//8)
                        self.assertFalse(int.from_bytes(bits,"little") >> case["n"])
                    else:
                        self.assertEqual(item["status"], "UNSAT")
                        self.assertRegex(item["proof"], r.SHA)
                        if version == "27":
                            for t in front:
                                self.assertEqual(item["proof"], t["proof_sha256"])
                                self.assertEqual(item["size"], t["trace_bytes"])
                                if "strict" in item:
                                    self.assertEqual(sum(item["strict"].values()),
                                                     t["stages"][0]["stats"]["proof_steps"])
                if case["result"] != "unknown":
                    statuses.add(case["result"].upper())
                self.assertLessEqual(len(statuses), 1)
                if "potential" in rec:
                    p = rec["potential"]
                    self.assertEqual(p["bound"], sum(p["initial"]))
                    self.assertEqual(p["excluded"], [t for t in p["goals"] if t < p["bound"]])
                    if "SAT" in statuses:
                        self.assertLessEqual(p["bound"], max(p["goals"]))
            self.assertEqual(set(observed),expected)


if __name__ == "__main__":
    unittest.main()
