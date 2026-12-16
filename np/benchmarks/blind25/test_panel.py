"""Protocol tests do not require downloads or invoke any solvers."""
from collections import Counter
import json
import unittest

from .data import HERE, LOCK, locked, selection, sha
from .report import analyze, markdown, metrics, paired, validate
from .run import digest, schedule
from .trial import ENGINES


def sample(engine, gbd, status, seconds):
    return dict(engine=engine,gbd=gbd,status=status,seed=0,seconds=seconds,
                par2=seconds if status in ("SAT","UNSAT") else 60,
                peak_bytes=20,solve_peak_bytes=15)


class PanelTests(unittest.TestCase):
    def test_lock(self):
        items = selection()["instances"]
        self.assertEqual(len({x["isohash"] for x in items}),40)
        self.assertEqual(sha(LOCK),"029cf2f26a569ed26f561c3b3e47c6e13072d02288c713d646e43c0c7ffd5bba")
        self.assertEqual(sum(r["bytes"] for r in locked()),3338123735)
        for record in locked():
            self.assertRegex(record["sha256"],r"^[a-f0-9]{64}$")
            self.assertRegex(record["xz_sha256"],r"^[a-f0-9]{64}$")

    def test_plan(self):
        steps = schedule()
        self.assertEqual(digest(steps),"89bb516fad70c5258df49d56766769562ad0ed78d251c0900a207ac0157ae880")
        self.assertEqual(len(set(steps)),600)
        self.assertEqual(Counter(step[2] for step in steps),{engine:120 for engine in ENGINES})
        for i in range(0,600,5):
            self.assertEqual(len({x[:2] for x in steps[i:i+5]}),1)
            self.assertEqual({x[2] for x in steps[i:i+5]},set(ENGINES))

    def test_paired(self):
        left = [sample("atlas",k,v,t) for k,(v,t) in enumerate(
            [("SAT",1),("TIMEOUT",30),("UNSAT",4),("TIMEOUT",30),("ERROR",1),("SAT",9)])]
        right = [sample("plain",k,v,t) for k,(v,t) in enumerate(
            [("ERROR",1),("SAT",3),("UNSAT",5),("TIMEOUT",30),("CHECK_TIMEOUT",1)])]
        p = paired(left+right,"atlas","plain")
        self.assertEqual((p["pairs"],p["wins"],p["losses"]),(5,1,1))
        self.assertEqual((p["both_verified"],p["neither"],p["shared_timeouts"]),(1,2,1))
        self.assertEqual(p["faster_on_both"],1)
        self.assertEqual(p["par2_delta"],-3)
        self.assertEqual(metrics(left)["par2_sum"],194)
        self.assertEqual(metrics(left)["verified"],3)
        self.assertEqual(metrics([])["par2_mean"],None)

    def test_no_credit_for_malformed_proof_result(self):
        r = sample("atlas","x","UNSAT",2)
        r.update(limit=1800000000,started="a",finished="b",claimed="unsat",
                 certificate="LRAT",exit_code=20,answer_sha256="b"*64,
                 proof_sha256="a"*64,check_seconds=1,trace_bytes=15)
        task = ("x",0,"atlas")
        validate(r,task,"unsat")
        for change in (dict(status="SAT"),dict(trace_bytes=0),dict(proof_sha256=""),
                       dict(check_seconds=-1),dict(limit=1),dict(par2=1),dict(certificate="DRAT"),
                       dict(seconds=31,par2=31),dict(status="ERROR")):
            with self.assertRaises(ValueError):
                validate(r | change,task,"unsat")

    def test_results_if_published(self):
        path = HERE/"results.json"
        if not path.exists():
            self.skipTest("run has not been published")
        report = json.loads(path.read_bytes())
        self.assertEqual(analyze(report["environment"],report["records"]),report["summary"])
        self.assertEqual((HERE/"RESULTS.md").read_text(encoding="utf-8"),markdown(report))
        for pair in report["summary"]["total"]["paired"]:
            self.assertEqual(pair["wins"]+pair["losses"]+pair["both_verified"]+pair["neither"],120)


if __name__ == "__main__":
    unittest.main()
