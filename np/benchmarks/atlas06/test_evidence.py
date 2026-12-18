"""Audit the archived experiment without running solvers or downloading inputs."""
from collections import Counter
import hashlib
import json
import lzma
import unittest

from .ablate import ARMS, LIMITS, order
from .cases import cases, HERE
from .seeds import JOBS, MODES


def load(file):
    return json.loads((HERE/file).read_bytes())


def solved(row):
    return row["status"] in ("SAT", "UNSAT")


def points(row):
    return row["seconds"] if solved(row) else 2*LIMITS["seconds"]


class Evidence(unittest.TestCase):
    def check_row(self, case, row):
        if solved(row):
            self.assertEqual(row["status"].lower(), case["result"])
            self.assertLessEqual(row["seconds"], LIMITS["seconds"])
            self.assertEqual(len(row["sha256"]), 64)
            self.assertGreaterEqual(row["check_s"], 0)
            cert = "LRAT" if row["backend"] == "cadical" else "DRAT"
            self.assertEqual(row["certificate"], "model" if row["status"] == "SAT" else cert)
        else:
            self.assertIn(row["status"], ("TIMEOUT", "CHECK_TIMEOUT"))
            self.assertNotIn("certificate", row)
        if row["stage"] != "applied":
            self.assertNotIn("moves", row)
            return
        self.assertEqual((row["n"], row["m"]), (case["n"], case["m"]))
        if row["mode"] == "sym":
            support = row["variables"]-row["n"]-1
            self.assertEqual(row["additions"], 4*support+2*row["touched"]+5)
            self.assertEqual(row["clauses"], row["m"]+1)
        else:
            self.assertEqual(row["variables"], row["n"]+row["moves"])
            self.assertEqual(row["clauses"], row["m"]-row["touched"]+row["additions"])
            self.assertLess(row["clauses"], row["m"])
            if row["mode"] == "bva":
                self.assertEqual(row["ties"], 0)

    def test_complete_pairs_and_totals(self):
        data = load("ablation.json")
        self.assertEqual(data["environment"]["limits"], LIMITS)
        by_arm = {(b, m): [] for b in ARMS for m in ARMS[b]}
        for case, item in zip(cases(), data["records"], strict=True):
            self.assertEqual(item["gbd"], case["gbd"])
            self.assertEqual(item["family"], case["family"])
            self.assertEqual(order(case), [(r["backend"], r["mode"]) for r in item["trials"]])
            for row in item["trials"]:
                self.check_row(case, row)
                self.assertLessEqual(row["peak"], 1_800_000_000)
                by_arm[row["backend"], row["mode"]].append(row)
        self.assertEqual([sum(map(solved, arm)) for arm in by_arm.values()], [2,1,2,2,2,2,1,2,2,2])
        self.assertEqual([round(sum(map(points, arm)), 3) for arm in by_arm.values()],
                         [369.419,383.106,365.280,365.268,369.512,
                          369.900,381.563,371.538,369.638,370.141])

    def test_same_proof_different_check_budget(self):
        old = load("../atlas04/fresh.json")
        prior = next(r for r in old["records"] if r["family"] == "reg-n" and r["engine"] == "kissat")
        self.assertEqual(prior["status"], "UNSAT")
        self.assertGreater(prior["check_seconds"], LIMITS["check_seconds"])
        failed = [(item["gbd"], t["unchecked_sha256"]) for item in load("ablation.json")["records"]
                  for t in item["trials"] if t["status"] == "CHECK_TIMEOUT"]
        self.assertEqual(failed, [(prior["gbd"], prior["proof_sha256"])]*5)

    def test_follow_up(self):
        records = load("seeds.json")["records"]
        self.assertEqual(Counter((r["family"], r["backend"], r["seed"], r["mode"]) for r in records),
                         Counter((*job, mode) for job in JOBS for mode in MODES))
        inputs = {c["family"]: c for c in cases()}
        for row in records:
            self.check_row(inputs[row["family"]], row)
        self.assertEqual(Counter((r["family"], r["backend"]) for r in records if solved(r)),
                         {("set-covering", "kissat"): 12, ("set-covering", "cadical"): 1})
        self.assertEqual([(r["mode"], r["seed"]) for r in records if solved(r) and r["backend"] == "cadical"],
                         [("sbva", 3)])

    def test_certificates(self):
        index = load("certificates/index.json")
        self.assertEqual([c["total_additions"] for c in index], [2561, 8919])
        for record in index:
            archive = (HERE/"certificates"/record["archive"]).read_bytes()
            self.assertEqual(hashlib.sha256(archive).hexdigest(), record["digest"])
            trace = lzma.decompress(archive)
            self.assertEqual(hashlib.sha256(trace).hexdigest(), record["trace_sha256"])
            lines = [line.split() for line in trace.splitlines()]
            self.assertEqual(sum(r[1] != b"d" for r in lines), record["total_additions"])
            self.assertEqual(lines[-1][1], b"0")
            first_delete = next(i for i, line in enumerate(lines) if line[1] == b"d")
            self.assertEqual(first_delete, record["additions"])
            self.assertEqual(len(lines[first_delete])-3, first_delete-1)
