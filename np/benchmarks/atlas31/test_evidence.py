"""Regression checks for the census, prefixed proofs and controller deadlines."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from np.native_sat import route
from .cases import HERE, cases
from .replay import all_prefixes
from .units import Prefix

LOCK = {
    "compared": "0ba75014c524b8f238e8a6603c38fb61e1751609365638b2958301d531d5d954",
    "after": "5416785fcb89bfc0302d7ce088db51a556fce2443d5d8055ade70bd2075514b9",
    "windows": "3608fb1d10f341c583e9bc53256988d127d667036460ca618b26d1be547c310c",
    "oracle": "088eff243b25ef5ec78ed2a61a3cb6f3476277643df4a560a03814034e92270f",
    "units": "ce64370e70ef9a98b3c514016bacbe6c8cd80aa13fbe61b25142b17ed8c990b9",
}


def read(name):
    data = (HERE/(name+".json")).read_bytes()
    if sha256(data).hexdigest()!=LOCK[name]:
        raise ValueError(name)
    return json.loads(data)


class Evidence(unittest.TestCase):
    def test_population(self):
        rows = cases()
        self.assertEqual(len(set(r["gbd"] for r in rows)),25)
        for tag in ("compared","after"):
            data = read(tag)
            self.assertEqual([r["gbd"] for r in rows],[r["gbd"] for r in data["trials"]])
            for row,t in zip(rows,data["trials"]):
                if tag=="compared":
                    self.assertEqual(row["sha256"],t["sha256"])
                else:
                    self.assertEqual(t["status"],"residual")
                for stage in ("up","bve"):
                    stats = t[stage]
                    self.assertEqual(stats["cut"],0)
                    self.assertEqual(stats["unsat"],0)
                    self.assertEqual(stats["chosen"],stats["total"]+stats["constrained"])
                    self.assertEqual(stats["profiled"],stats["chosen"])
                    self.assertLessEqual(stats["max_width"],14)
                    self.assertTrue(all(5<=int(x)<=200 for x in stats["sizes"]))
                    self.assertTrue(all(0<=int(x)<=10 for x in stats["boundaries"]))
                    self.assertEqual(sum(int(x)*v for x,v in stats["sizes"].items()),stats["interior"])
                    self.assertLessEqual(stats["saved_vars"],stats["interior"])
                    self.assertLessEqual(stats["blocked_shrink"],stats["shrink"])
        self.assertEqual(read("after")["binary"],read("compared")["binary"])
        self.assertEqual(read("oracle")["regions"],141)

    def test_totals(self):
        fields = ("chosen","shrink","saved_vars","blocked_shrink","distinct_units",
                  "beyond_local_units","new_bins","beyond_local_bins")
        for tag,stage,expected in [
                ("compared","bve",(76526,51130,361058,7996,746,21,260700,104862)),
                ("after","up",(411,375,2468,345,3,1,2036,137))]:
            data = read(tag)["trials"]
            self.assertEqual(tuple(sum(t[stage][k] for t in data) for k in fields),expected)

    def test_proof_replay(self):
        record = read("units")
        self.assertEqual(all_prefixes(),{"792b33e1":14,"7f3b4902":62,"cd361d33":65})
        after = read("after")
        for t in after["trials"]:
            if t["gbd"] in record["residuals"]:
                result = record["residuals"][t["gbd"]]
                self.assertEqual(result["input"],t["sha256"])
                hidden = {tuple(sorted(v for v in (x,y) if v))
                          for x,y,_,full in result["units"][2] if not full}
                self.assertEqual(set(map(tuple,result["targets"])),hidden)
            else:
                self.assertEqual(t["up"]["beyond_local_bins"]+t["up"]["distinct_units"],0)
        self.assertEqual([sum(1 for *_,g in stage if not g) for stage in record["raw"]["units"]],
                         [14,21,0])
        p = Prefix(2)
        p.put(1,[1,2])
        p.put(2,[1,-2])
        with self.assertRaises(ValueError):
            p.add([1],[1])
        with self.assertRaises(ValueError):
            p.add([-1],[1,2])
        self.assertEqual(p.add([1],[1,2]),3)

    def test_controller_trials(self):
        trials = read("windows")["trials"]
        self.assertEqual(len(trials),66)
        self.assertEqual(len(set(t["gbd"] for t in trials)),25)
        counts = Counter()
        for t in trials:
            extensions = [k for k in t["stats"] if k.endswith("_extension")]
            if extensions:
                self.assertTrue(t["enabled"])
                self.assertEqual(len(extensions),1)
                counts[t["gbd"][:8],extensions[0]]+=1
                self.assertEqual(t["status"],"UNSAT")
            if t["status"]=="UNSAT":
                self.assertEqual(t["certificate"],"LRAT")
        self.assertEqual(counts,{("b400f236","binary_extension"):3,
                                 ("0a11a3dc","support_extension"):3})


class Controller(unittest.TestCase):
    def test_hard_deadline_and_disable(self):
        for duration in (0,0.2):
            with tempfile.TemporaryDirectory() as name:
                with patch.object(route,"perf_counter",return_value=10), \
                     patch.object(route,"attempt",return_value=("UNKNOWN",10.01,{})) as call:
                    route.solve(Path(__file__),Path(name)/"result",backend="none",
                                seconds=0.2,support_ms=6000 if duration else 0,binary_ms=600)
                    self.assertEqual(call.call_args.kwargs["support_deadline"],10+duration)
                    self.assertEqual(call.call_args.kwargs["binary_deadline"],10.2)
            for x in (-1,float("nan"),float("inf")):
                with self.assertRaises(ValueError):
                    route.solve(Path(__file__),Path(name)/"result",binary_ms=x)

    def test_markers_are_scoped(self):
        for engine,marker,until in [
                ("front","c binary-ready",3),("front","c support-ready",7),
                ("front","c binary-ready EXTRA",0),("front","c ignored\nc support-ready",0),
                ("cadical","c support-ready",0)]:
            for now in (2,8):
                with tempfile.TemporaryDirectory() as name, \
                     patch.object(route,"Timer") as timer, patch.object(route,"Event") as event, \
                     patch.object(route,"perf_counter",return_value=now), \
                     patch.object(route.subprocess,"Popen") as process:
                    child=process.return_value.__enter__.return_value
                    def write(*args,stdout,**kw):
                        stdout.write((marker+"\ns UNKNOWN\n").encode())
                        stdout.flush()
                        return process.return_value
                    process.side_effect=write
                    timer.return_value.start.side_effect=lambda:timer.call_args.args[1]()
                    event.return_value.wait.return_value=now<until
                    child.wait.return_value=0
                    status,end,stats=route.attempt(engine,"input",Path(name),1,0,
                                                  support_deadline=7,binary_deadline=3)
                    self.assertEqual(status,"UNKNOWN" if now<until else "TIMEOUT")
                    self.assertEqual(child.kill.called,now>=until)
                    self.assertEqual(any(k.endswith("_extension") for k in stats),bool(until))


if __name__=="__main__":
    unittest.main()
