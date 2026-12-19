"""Audit recorded checks and re-simulate the constructive witnesses offline."""
from collections import Counter
import hashlib
import json
from pathlib import Path
import unittest

from .measure import fixtures
from .study import LOCK, sign

HERE = Path(__file__).parent


def read(name):
    return json.loads((HERE/name).read_bytes())


class Evidence(unittest.TestCase):
    def setUp(self):
        self.public = {item["gbd"]:item["sha256"]
                       for item in json.loads(LOCK.read_bytes())["instances"]
                       if item["family"]=="rubikcube"}

    def test_paired_runs(self):
        previous = read("../atlas21/replay.json")
        panel = read("projection.json")
        self.assertEqual(panel["previous"], previous["current"])
        self.assertEqual(panel["checker"], previous["checker"])
        self.assertNotEqual(panel["current"], panel["previous"])
        inputs = {tag:hashlib.sha256(data).hexdigest() for tag,data in fixtures()}
        self.assertEqual(len(inputs), 36)
        inputs.update(self.public)
        checked = Counter()
        matching = {item["gbd"]:item["sha256"]
                    for item in json.loads(LOCK.read_bytes())["instances"]
                    if item["family"]=="perfect-matching"}
        inputs.update(matching)
        controls = {case["gbd"]:case["runs"] for case in previous["cases"]}
        for case in panel["cases"]:
            tag = case["name"]
            self.assertEqual(case["sha256"], inputs.pop(tag))
            arms = case["runs"]
            self.assertEqual(set(arms), {"21","off","22"})
            if tag in matching:
                for arm, prior in (("21","21"),("off","off"),("22","21")):
                    baseline = next(x for x in controls[tag] if x["arm"]==prior)
                    self.assertEqual(arms[arm]["path"], baseline["path"])
                    self.assertEqual(arms[arm].get("proof"), baseline.get("digest"))
                continue
            for arm in ("21","off"):
                self.assertEqual(arms[arm], {"path":"miss"})
            result = arms["22"]
            if tag in self.public:
                self.assertEqual(result, {"path":"miss"})
                continue
            kind = tag.split("-")[0]
            self.assertEqual(result["path"], "implied-"+kind)
            self.assertGreater(result["recovered"], 0)
            checked[result["checked"]] += 1
            if "-sat-" in tag:
                self.assertEqual(result["checked"], "model")
            else:
                self.assertEqual(result["checked"], "LRAT")
                self.assertEqual(len(bytes.fromhex(result["proof"])), 32)
                self.assertGreater(result["proof_steps"], result.get("closure",0))
            if kind=="field":
                self.assertEqual(result["field"], int(tag.split("-")[1]))
                self.assertGreater(result["auxiliary"], 0)
                self.assertNotIn("closure", result)
            else:
                self.assertEqual(result["closure"], result["recovered"])
                self.assertGreaterEqual(result["longest"], 3)
        self.assertEqual(inputs, {})
        self.assertEqual(checked, {"LRAT":21,"model":15})

    def test_projection(self):
        expected = {"446faa67":(11,2818,146635,9), "047c92e7":(10,226,883485,12)}
        for rec in read("study.json"):
            self.assertEqual(rec["sha256"], self.public.pop(rec["gbd"]))
            k,n,m,r = expected[rec["gbd"][:8]]
            self.assertEqual(rec["cut"], k)
            self.assertEqual(rec["normalized"], {"3":6,"4":4*k+28,"6":17})
            self.assertEqual(rec["moves"], [18]*(k-1)+[12]+[10]*(17-k))
            self.assertEqual(rec["pins"], [144]+[0]*(k-1)+[48]+[0]*(16-k)+[144])
            self.assertEqual(rec["adjacent"], [9]*16)
            self.assertEqual(rec["pair_projection"]["passed"], 190)
            self.assertEqual(rec["pair_projection"]["states"][-1], 190)
            run = rec["analysis"]
            self.assertEqual(run["boundary_states"], n)
            self.assertEqual(run["suffix_states"], m)
            self.assertEqual(run["joins"], 0)
            self.assertLessEqual(n, run["ordered_hits"])
            self.assertLessEqual(run["ordered_hits"], run["prefix_hits"])
            self.assertEqual(run["extra"]+17-k, r)
            self.assertEqual(run["prefix_length"], k)
            self.assertEqual(len(run["walk"]), k+r)
            self.assertTrue(set(run["walk"][k:]) <= set(rec["restricted"]))
        self.assertFalse(self.public)

    def test_twists_and_walks(self):
        for rec in read("study.json"):
            parity = []
            for part in rec["coordinates"]:
                state, actions, q = part["initial"], part["actions"], part["q"]
                self.assertEqual(sorted(x//q for x in state), list(range(24//q)))
                self.assertEqual(sum(state)%q, 0)
                self.assertEqual(len(actions), 18)
                parity.append([sign(state)]+[sign(a[::q]) for a in actions])
                for i,a in enumerate(actions):
                    self.assertEqual(sorted(a), list(range(24)))
                    self.assertEqual(sum(a[::q])%q, 0)
                    self.assertTrue(any([inv[x] for x in a]==list(range(24)) for inv in actions))
                    for x,y in enumerate(a):
                        self.assertEqual(y//q, a[x-x%q]//q)
                        self.assertEqual(y%q, (x+a[x-x%q])%q)
                        if i in rec["restricted"]:
                            self.assertEqual(y%q, x%q)
                            if q==2:
                                self.assertEqual(y<16, x<16)
                for move in rec["analysis"]["walk"]:
                    state = [actions[move][x] for x in state]
                self.assertEqual(state, list(range(0,24,q)))
            self.assertEqual(parity[0], parity[1])
            self.assertEqual(rec["parity"], [p[0] for p in parity])
