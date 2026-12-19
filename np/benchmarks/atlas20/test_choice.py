"""Cross-check archived measurements without server access or benchmark CNFs."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import unittest

HERE = Path(__file__).parent


def read(name):
    return json.loads((HERE/(name+".json")).read_bytes())


def digest(name):
    return sha256((HERE/name).read_bytes().replace(b"\r\n",b"\n")).hexdigest()


class ChoiceEvidence(unittest.TestCase):
    def test_paired_search_and_independent_checking(self):
        data = read("choice")
        cases = data["cases"]
        pairs = {(r["key"], r["mode"]):r for r in cases}
        self.assertEqual(len(pairs),80)
        self.assertEqual(set(pairs),{(k,m) for k in data["inputs"] for m in data["modes"]})
        self.assertEqual(Counter(r["status"] for r in cases),
                         {"VERIFIED":15,"TIMEOUT":9,"UNKNOWN":56})
        self.assertEqual({r["key"] for r in cases if r["status"]=="TIMEOUT"},{"7fe153ce"})
        self.assertEqual(data["checker"],read("interval")["checker"])
        reference = {c["gbd"][:8]:c for f in ("atlas10/inputs0","atlas10/inputs1","atlas11/inputs0",
                                              "atlas13/long_inputs0","atlas13/long_inputs1")
                     for c in read("../"+f)["instances"]}
        for k,c in data["inputs"].items():
            self.assertEqual(c,reference[k])
            self.assertEqual(c["result"],"unsat")
            for mode,ctrl in (("depth4","observe4"),("depth8","observe8"),
                              ("screen","observe_screen"),("root","observe0")):
                active,observe = pairs[k,mode],pairs[k,ctrl]
                for field in ("observed","attached","cpu"):
                    self.assertEqual(active[field],observe[field])
                if active["status"]=="UNKNOWN" and not active["hits"]:
                    for field in ("conflicts","decisions","probes"):
                        self.assertEqual(active[field],observe[field])
            screen = pairs[k,"screen"]
            self.assertEqual(screen["screen"]["candidates"],screen["observed"])
            if k in {"166e1e5a","37202173","7fe153ce"}:
                self.assertEqual((screen["attached"],screen["observed"]),(0,0))
            if k in {"6ddda968","981b0e85","ff706804","18416a9a"}:
                for m in ("initial","depth4","depth8"):
                    r=pairs[k,m]
                    self.assertEqual((r["status"],r["hits"],r["code"]),("VERIFIED",1,20))
                    self.assertEqual(len(r["sha256"]),64)
                    self.assertEqual(r["scans"][0]["guard"],[])
        active=[s for r in cases if not r["mode"].startswith("observe") for s in r["scans"]]
        self.assertEqual(Counter(s.get("result","incomplete") for s in active),
                         {"miss":181,"hit":36,"cap":2,"incomplete":2})
        for s in active:
            if s.get("result")=="hit":
                self.assertGreater(s["support"]["original"],0)
                self.assertEqual(s["support"]["derived"],0)

    def test_screened_replay_is_not_an_extra_solve(self):
        data=read("choice")
        r=next(c for c in data["cases"] if c["key"]=="6ddda968" and c["mode"]=="screen")
        hits=[s for s in r["scans"] if s.get("result")=="hit"]
        self.assertEqual((r["hits"],r["status"]),(21,"UNKNOWN"))
        self.assertEqual({len(s["guard"]) for s in hits},set(range(1,9)))
        self.assertEqual(sum(s["steps"] for s in hits),1225519)
        replay=read("replay")
        self.assertEqual(replay["binary"],data["binary"])
        self.assertEqual(replay["bytes"],r["bytes"])
        self.assertEqual(len(set(replay["labels"])),len(hits))
        self.assertEqual(replay["labels"],sorted(replay["labels"]))
        self.assertLessEqual(max(replay["labels"]),replay["last_id"])
        self.assertTrue(replay["verified"])
        self.assertFalse(replay["bad_accepted"])

    def test_larger_sudoku_caps(self):
        data=read("sudoku")
        self.assertEqual(data["binary"],read("choice")["binary"])
        trials={r["mode"]:r for r in data["cases"]}
        for mode, ctrl, depth in (("root","observe0",0),("depth4","observe4",4),("depth8","observe8",8)):
            a,b=trials[mode],trials[ctrl]
            self.assertEqual((a["status"],a["hits"],a["expired"]),("UNKNOWN",0,0))
            self.assertEqual([len(s["guard"]) for s in a["scans"]],list(range(depth+1)))
            for key in ("decisions","conflicts","observed","cpu"):
                self.assertEqual(a[key],b[key])
            for s in a["scans"]:
                self.assertGreater(s["slices"],0)
                self.assertEqual(s["selected"],0)

    def test_memory_ablation(self):
        data=read("tuning")
        self.assertEqual(data["input"]["gbd"][:8],"5a72cb58")
        r={tuple(t["flags"]):t["solve"] for t in data["trials"]}
        self.assertEqual(len(r),5)
        self.assertEqual(Counter(t["status"] for t in r.values()),{"OOM":4,"TIMEOUT":1})
        self.assertEqual(r["--arena=false",]["status"],"TIMEOUT")
        for t in r.values():
            self.assertLessEqual(t["peak"],12_000_000_000)
            self.assertGreater(t["advised"],0)
            self.assertEqual(t["advised"]%(64<<20),0)
            self.assertLessEqual(t["advised"],t["bytes"])

    def test_frozen_submission_followup(self):
        plan,lock,runs,witnesses=map(read,("transferplan","transferinputs","transfer","witnesses"))
        self.assertEqual(plan["runner"],digest("transfer.py"))
        self.assertEqual(lock["plan"],digest("transferplan.json"))
        for result in (runs,witnesses):
            self.assertEqual(result["lock"],digest("transferinputs.json"))
        known=[c for i in [0,1] for c in read("../atlas13/long_inputs"+str(i))["instances"]]
        self.assertEqual(len(plan["instances"]),3)
        for c,r in zip(plan["instances"],lock["instances"],strict=True):
            self.assertEqual({k:r[k] for k in c},c)
            self.assertEqual(c["result"],"unknown")
            for field in ("gbd","isohash"):
                self.assertNotIn(c[field],{x[field] for x in known})
        rows=runs["trials"]
        self.assertEqual(len(rows),18)
        self.assertEqual(len({(r["key"],r["backend"],r["release"]) for r in rows}),18)
        self.assertEqual(sum(w["controls"]["deletions"] for w in witnesses["cases"]),168)
        for c in witnesses["cases"]:
            audit=c["audit"]
            self.assertEqual(len(audit["core_ids"]),audit["slots"]+1)
            self.assertEqual(audit["matched"],audit["rows"]-1)
            self.assertEqual(c["controls"]["deletions"],len(audit["core_ids"]))
            hits=[r for r in rows if r["key"]==c["key"] and r["release"]=="atlas20"]
            self.assertEqual({r["backend"] for r in hits},set(plan["backends"]))
            self.assertEqual(len({r["proof_sha256"] for r in hits}),1)
            for hit in hits:
                self.assertEqual(hit["details"]["path"],"component-hall")
                self.assertEqual(hit["front_status"],"UNSAT")
                self.assertTrue(hit["verified"])
                self.assertEqual(hit["format"],"text LRAT")
                self.assertEqual(hit["checker"],0)

        legacy=[r for r in rows if r["release"]=="atlas13"]
        self.assertEqual(len(legacy),9)
        for r in legacy:
            self.assertEqual(r["status"],"TIMEOUT")
            self.assertFalse(r["verified"])
            self.assertGreaterEqual(r["solve_s"],plan["seconds"])
            self.assertGreater(r["advised"],0)
            self.assertLessEqual(r["advised"],r["proof_bytes"])
            self.assertEqual(r["advised"]%plan["advice_bytes"],0)
