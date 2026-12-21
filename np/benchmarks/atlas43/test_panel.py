"""Audit evidence without downloading formulas or running solvers."""
from collections import Counter
import json
from hashlib import sha256
import unittest

from .report import ARMS, HERE, read, hit, breakdown, load, profile, chart, choice, front, replays


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


class MultiYear(unittest.TestCase):
    def test_population(self):
        plan = read("freeze")
        self.assertEqual(digest(HERE/"selection.json"),plan["selection"])
        self.assertEqual((plan["front_ms"],plan["proof_ms"],plan["seconds"],plan["check_s"]),
                         (100,5000,60,180))
        self.assertEqual(plan["bytes"],4_000_000_000)
        meta = read("selection")
        self.assertEqual((meta["entries"],meta["eligible_entries"]),(2800,2439))
        self.assertEqual(sum(meta["exclusions"].values()),361)
        cases,_=load()
        self.assertEqual(len(cases),120)
        for k in ("gbd","isohash","sha256"):
            self.assertEqual(len({c[k] for c in cases}),120)
        self.assertEqual(len({c["family"] for c in cases}),74)
        self.assertEqual({c["year"] for c in cases},set(range(2020,2027)))
        self.assertEqual(Counter(c["result"] for c in cases),{"sat":50,"unsat":55,"unknown":15})
        self.assertEqual(sum(c["prior"] for c in cases),30)
        for c,r in zip(cases,meta["instances"],strict=True):
            self.assertTrue(r.items()<=c.items())
        for shard in range(2):
            name="inputs"+str(shard)
            self.assertEqual(read(name)["plan"],digest(HERE/"freeze.json"))
            d=read("measurements"+str(shard))
            self.assertEqual(d["lock"],digest(HERE/(name+".json")))
            self.assertEqual(len(d["trials"]),180)
            self.assertEqual({r["index"] for r in d["trials"]},set(plan["shards"][shard]))
        self.assertLess((plan["lanes"]*plan["bytes"]+2_000_000_000)*2,251*2**30)

    def verify_trial(self,t):
        self.assertEqual(t["cpu"],32+t["index"]%30)
        self.assertGreater(t["peak"],0)
        self.assertIn(t["status"],{"SAT","UNSAT","TIMEOUT","UNKNOWN","OOM","CHECK_OOM","CHECK_TIMEOUT"})
        if not hit(t):
            return
        self.assertLessEqual(t["seconds"],60)
        self.assertGreater(t["check_seconds"],0)
        self.assertIn(t["engine"],("front",t["arm"]))
        self.assertEqual(t["stages"][0]["engine"],"front")
        self.assertEqual(t["stages"][-1]["status"],t["status"])
        if t["status"]=="SAT":
            self.assertEqual(t["certificate"],"model")
        else:
            self.assertEqual(t["certificate"],"LRAT" if t["engine"] in ("cadical","front") else "DRAT")
            self.assertEqual(len(t["proof_sha256"]),64)
            self.assertGreater(t["trace_bytes"],0)

    def test_results(self):
        cases,rows=load()
        self.assertEqual(set(rows),{(i,a) for i in range(120) for a in ARMS})
        for (i,_),t in rows.items():
            self.assertEqual(t["gbd"],cases[i]["gbd"])
            self.verify_trial(t)
        scores=profile(cases,rows)
        self.assertEqual((HERE/"RESULTS.md").read_text(encoding="utf-8"),breakdown(cases,rows))
        self.assertEqual(len(scores),120)

    def test_secondary(self):
        cases,rows=load()
        for shard in ("0","1"):
            d=read("memory"+shard)
            self.assertEqual(d["primary"],digest(HERE/("measurements"+shard+".json")))
            self.assertEqual(d["bytes"],12_000_000_000)
            ids=read("freeze")["shards"][int(shard)]
            self.assertEqual(Counter((t["index"],t["arm"]) for t in d["trials"]),
                             Counter(k for k,t in rows.items() if k[0] in ids and
                                     t["status"] in ("OOM","CHECK_OOM")))
            for t in d["trials"]:
                key=t["index"],t["arm"]
                self.assertEqual(t["gbd"],rows[key]["gbd"])
                self.verify_trial(t)
                if hit(t):
                    label=profile(cases,rows)[key[0]]["known"]
                    self.assertIn(label,("UNKNOWN",t["status"]))

    def test_workload(self):
        cases,rows=load()
        cs=profile(cases,rows)
        self.assertEqual(Counter(tuple(c["wins"]) for c in cs),
                         {():71,ARMS:31,("cadical",):3,("ae",):3,("kissat",):3,
                          ("cadical","ae"):3,("kissat","ae"):3,("cadical","kissat"):3})
        self.assertEqual(Counter(c["known"] for c in cs if 0<len(c["wins"])<3),
                         {"SAT":15,"UNSAT":3})
        self.assertEqual(Counter(c["known"] for c in cs if not c["any"]),
                         {"SAT":25,"UNSAT":33,"UNKNOWN":13})
        picks=[rows[i,choice(c)] for i,c in enumerate(cs)]
        self.assertEqual(sum(map(hit,picks)),41)
        self.assertEqual(sum(t["status"]=="OOM" for t in picks),8)
        self.assertEqual(sum(c["screen"] for c in cs),14)
        grants=[t for t in rows.values() if t["stages"][0]["stats"].get("proof_extension")]
        self.assertEqual(len(grants),3)
        self.assertTrue(all(front(t) for t in grants))
        self.assertEqual((HERE/"pareto.html").read_text(encoding="utf-8"),chart(cases,rows))

    def test_diagnostics(self):
        cases,rows=load()
        self.assertEqual(Counter(t["status"] for t in replays()),{"TIMEOUT":18,"OOM":4})
        old,new={},{}
        for shard in ("0","1"):
            primary=digest(HERE/("measurements"+shard+".json"))
            for key,results in (("screen",old),("corrected",new)):
                archive=read(key+shard)
                self.assertEqual((archive["primary"],archive["front_ms"]),(primary,2000))
                g=[t["gbd"] for t in archive["trials"]]
                self.assertEqual(len(g),len(set(g)))
                self.assertTrue(set(g).isdisjoint(results))
                results.update({t["gbd"]:t for t in archive["trials"]})
        self.assertEqual(read("corrected0")["front"],read("corrected1")["front"])
        self.assertNotEqual(read("corrected0")["front"],read("freeze")["binaries"]["front"])
        self.assertEqual(set(old),{t["gbd"] for t in rows.values()
                                   if t["stages"][0]["status"]=="TIMEOUT"})
        self.assertEqual(Counter(t["status"] for t in old.values()),
                         {"UNKNOWN":30,"TIMEOUT":1,"CRASH":1})
        crash,=[g for g,t in old.items() if t["status"]=="CRASH"]
        self.assertEqual((crash[:8],new[crash]["status"]),("11f7856b","UNKNOWN"))
        self.assertEqual(set(new),{c["gbd"] for c in cases})
        self.assertEqual(Counter(t["status"] for t in new.values()),
                         {"SAT":1,"UNSAT":13,"TIMEOUT":1,"UNKNOWN":105})
        for i,c in enumerate(cases):
            r=new[c["gbd"]]
            for a in ARMS:
                t=rows[i,a]
                self.assertEqual(hit(r),front(t))
                if front(t):
                    self.assertEqual((r["status"],r["certificate"],r["proof"]),
                                     (t["status"],t["certificate"],t.get("proof_sha256")))

    def test_strict(self):
        cases,rows=load()
        for shard in ("0","1"):
            audit=read("strict"+shard)
            self.assertEqual(audit["primary"],digest(HERE/("measurements"+shard+".json")))
            ids=read("freeze")["shards"][int(shard)]
            expected={(t["gbd"],t["proof_sha256"],t["stages"][0]["stats"]["proof_steps"])
                      for (i,_),t in rows.items() if i in ids and front(t) and t["status"]=="UNSAT"}
            actual={(t["gbd"],t["proof_sha256"],t["rup"]+t["pure"]+t["rat"]) for t in audit["traces"]}
            self.assertEqual(len(actual),len(audit["traces"]))
            self.assertEqual(actual,expected)
        self.assertEqual({c["gbd"][:8]:c["known"] for c in profile(cases,rows)
                          if c["result"]=="unknown" and c["any"]},
                         {"110f8eb8":"UNSAT","21415e80":"UNSAT"})

    def test_late(self):
        old=json.loads((HERE.parent/"atlas42/diagnostic42.json").read_bytes())[0]
        d=read("late")
        t=d["result"]
        self.assertEqual((d["gbd"],d["proof_ms"]),(old["gbd"],5000))
        self.assertEqual(d["binaries"],read("freeze")["binaries"])
        self.assertEqual(t["proof_sha256"],old["proof"])
        self.assertEqual(t["status"],"UNSAT")
        self.assertLessEqual(t["seconds"],5)
        self.assertGreater(t["check_seconds"],0)
        self.assertEqual(t["stages"][0]["stats"]["proof_extension"],1)
