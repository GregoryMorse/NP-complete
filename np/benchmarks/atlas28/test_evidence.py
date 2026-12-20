"""Offline consistency checks. Full replays require the three pinned CNFs."""
import json
import unittest

from .puzzle import HERE, snapshot


class Records(unittest.TestCase):
    def test_puzzle(self):
        data = json.loads((HERE/"puzzle.json").read_bytes())
        self.assertEqual(data["input"],snapshot("ceed053b")["sha256"])
        self.assertEqual(data["disabled"],"UNKNOWN")
        self.assertTrue(data["strict_rejected"] and data["lrat_rejected"])
        self.assertEqual(len(data["trials"]),3)
        self.assertEqual(len({t["proof_sha256"] for t in data["trials"]}),1)
        self.assertEqual(set(data["strict"]),{"rat","rup","pure"})
        self.assertTrue(all(v>0 for v in data["strict"].values()))
        for t in data["trials"]:
            self.assertEqual((t["status"],t["certificate"],t["engine"]),("UNSAT","LRAT","front"))
            self.assertEqual(t["trace_bytes"],86438695)
            self.assertEqual(len(t["stages"]),1)
            s = t["stages"][0]["stats"]
            self.assertEqual(s["path"],"transport-hall")
            self.assertEqual(s["planning_extension"],1)
            self.assertEqual(s["proof_steps"],sum(data["strict"].values()))
            n=s["horizon"]
            self.assertEqual((n,s["payments"],s["transport_bound"]),(33,n+1,35))
            self.assertEqual(s["proof_steps"]-(11*n**3-6*n**2-2*n)//3,468483)

    def test_projections(self):
        data=json.loads((HERE/"verification.json").read_bytes())
        self.assertEqual((data["memory_bytes"],data["timeout_s"]),(4000000000,60))
        for key,status,a,m in (("02f6ca52","OOM",273388,704),("889b6d29","TIMEOUT",6,12)):
            case=data["records"][key]
            src=snapshot(key)
            self.assertEqual((case["input"],case["n"],case["m"]),
                             (src["sha256"],src["n"],src["m"]))
            control,merged=case["units"],case["both"]
            self.assertEqual(control["prefix"],control["constants"])
            self.assertEqual(control["constants"],merged["constants"])
            self.assertEqual((merged["and_aliases"],merged["mux_aliases"]),(a,m))
            self.assertEqual(merged["prefix"],merged["constants"]+2*a+6*m)
            self.assertLess(merged["rows"],control["rows"])
            for item in (control,merged):
                self.assertEqual(item["solver"]["status"],status)
                self.assertGreater(item["check"]["seconds"],0)
                for artifact in ("map","lrat","cnf"):
                    self.assertGreater(item[artifact]["bytes"],0)
                    self.assertEqual(len(bytes.fromhex(item[artifact]["sha256"])),32)
        big=data["records"]["02f6ca52"]
        self.assertEqual(big["original"]["solver"]["status"],"OOM")
        self.assertLess(big["both"]["load"]["rss_kib"],big["units"]["load"]["rss_kib"])
