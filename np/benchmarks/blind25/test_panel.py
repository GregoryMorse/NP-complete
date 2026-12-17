"""Protocol tests do not require downloads or invoke any solvers."""
from collections import Counter
from contextlib import redirect_stdout
import io
import json
import unittest

from .data import HERE, LOCK, locked, selection, sha
from .memory_study import BUDGETS, WORKERS, pairs, summarize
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

    def test_large_input_pairs(self):
        study = pairs()
        self.assertEqual(len(study),135)
        large = {r["gbd"] for r in locked() if r["bytes"]>=100_000_000}
        expected = [task for task in schedule() if task[0] in large]
        self.assertEqual([x[:3] for x,y in study],expected)
        self.assertEqual(len(set(expected)),135)
        self.assertEqual(WORKERS*max(BUDGETS),72_000_000_000)
        for x,y in study:
            self.assertEqual(x[:3],y[:3])
            self.assertEqual({x[3],y[3]},set(BUDGETS))

    def test_linux_records_if_published(self):
        path = HERE/"linux.json"
        if not path.exists():
            self.skipTest("server run has not been published")
        self.assertEqual(sha(path),"53c23ddd9dd0f3e82a3f13c0225f092a99709e18d43cf35902f0f98823241615")
        study = json.loads(path.read_bytes())
        with redirect_stdout(io.StringIO()):
            summarize(study)
        rows = study["records"]
        counts = Counter()
        for i in range(0,len(rows),2):
            low,high = sorted(rows[i:i+2],key=lambda r:r["budget"])
            self.assertEqual(high["oom_kill"],0)
            self.assertEqual(low["oom_kill"],int(low["status"]=="ERROR"))
            counts[low["status"],high["status"]] += 1
        self.assertEqual(counts,{("ERROR","SAT"):24,("ERROR","TIMEOUT"):60,
                                 ("SAT","SAT"):6,("TIMEOUT","TIMEOUT"):42,
                                 ("CHECK_TIMEOUT","CHECK_TIMEOUT"):3})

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

    def test_peak_above_cap_retained_only_for_misses(self):
        task = ("x",0,"atlas")
        r = sample("atlas","x","ERROR",1)
        r.update(limit=1800000000,started="a",finished="b",peak_bytes=1811140608)
        validate(r,task,"sat")
        self.assertEqual(metrics([r])["total_job_peak_bytes"],1811140608)
        self.assertEqual(metrics([r])["verified"],0)
        with self.assertRaisesRegex(ValueError,"exceeds job budget"):
            validate(r | dict(status="SAT",par2=1),task,"sat")
        with self.assertRaises(ValueError):
            validate(r | dict(limit=2000000000),task,"sat")

    def test_results_if_published(self):
        path = HERE/"results.json"
        if not path.exists():
            self.skipTest("run has not been published")
        report = json.loads(path.read_bytes())
        self.assertEqual(analyze(report["environment"],report["records"]),report["summary"])
        self.assertEqual((HERE/"RESULTS.md").read_text(encoding="utf-8"),markdown(report))
        for pair in report["summary"]["total"]["paired"]:
            self.assertEqual(pair["wins"]+pair["losses"]+pair["both_verified"]+pair["neither"],120)

    def test_published_comparison(self):
        path = HERE/"results.json"
        if not path.exists():
            self.skipTest("run has not been published")
        self.assertEqual(sha(path),"49d5434e55a14efea96fb85f1c9ca9fd4de5b79d034c1267605b8ab32060de41")
        report = json.loads(path.read_bytes())
        self.assertTrue(report["environment"]["configuration"]["same_as_original"])
        rows = report["records"]
        verified = [r for r in rows if r["status"] in ("SAT","UNSAT")]
        self.assertEqual(Counter(r["certificate"] for r in verified),{"model":82,"LRAT":9,"DRAT":8})
        solved = {e:{(r["gbd"],r["seed"]):r for r in verified if r["engine"]==e} for e in ENGINES}
        self.assertEqual(solved["atlas"].keys(),solved["cadical"].keys())
        self.assertEqual(solved["atlas"].keys(),solved["plain"].keys())
        self.assertEqual(len(solved["atlas"].keys() | solved["kissat"].keys()),27)
        for key,row in solved["atlas"].items():
            other = solved["plain"][key]
            self.assertEqual(row["stats"]["path"],"cdcl")
            for name in ("decisions","conflicts"):
                self.assertEqual(row["stats"][name],other["stats"][name])
            self.assertEqual(row.get("proof_sha256"),other.get("proof_sha256"))
        over = [r for r in rows if r["peak_bytes"]>r["limit"]]
        self.assertEqual(Counter(r["status"] for r in over),{"ERROR":61})


if __name__ == "__main__":
    unittest.main()
