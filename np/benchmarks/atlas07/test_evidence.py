"""Cross-check archived score, comparison accounting, role map and proof lengths."""
from collections import Counter
import json
from statistics import median
import unittest

from np.benchmarks.atlas06.cases import cases
from np.tests.test_native_chain import expanded, size
from .roles import identify
from .trials import HERE, JOBS, LIMITS, TARGETS


def read(name):
    return json.loads((HERE/name).read_bytes())


class Archived(unittest.TestCase):
    def test_matched_trials(self):
        data = read("results.json")
        self.assertEqual(data["environment"]["limits"], LIMITS)
        rows = data["records"]
        self.assertEqual([(r["family"],r["backend"],r["mode"],r["seed"]) for r in rows], JOBS)
        self.assertEqual(Counter(r["status"] for r in rows), {"UNSAT":18,"TIMEOUT":69,"CHECK_TIMEOUT":3})
        self.assertEqual(max(r["peak"] for r in rows), 353529856)
        for row in rows:
            mode, family = row["mode"], row["family"]
            self.assertEqual(row["stage"], "stock" if mode == "stock" else "applied")
            if row["backend"] == "kissat" and family == TARGETS[-1] and mode == "chain":
                self.assertEqual(row["status"], "CHECK_TIMEOUT")
                self.assertNotIn("certificate", row)
            elif mode == "chain" or (mode == "relabel" and row["backend"] == "kissat" and family == TARGETS[0]):
                self.assertEqual(row["status"], "UNSAT")
                self.assertEqual(row["certificate"], "LRAT" if row["backend"] == "cadical" else "DRAT")
                self.assertLessEqual(row["seconds"], LIMITS["seconds"])
                self.assertLessEqual(row["check_s"], LIMITS["check_seconds"])
            else:
                self.assertEqual(row["status"], "TIMEOUT")
        for family, ms in zip(TARGETS, [72,177,1186], strict=True):
            group = [r for r in rows if r["family"] == family]
            subset = [r for r in group if r["mode"] == "chain" and r["backend"] == "cadical"]
            self.assertEqual(round(1000*median(r["seconds"] for r in subset)), ms)
            self.assertEqual(len({r["blocks_sha256"] for r in group if r["mode"] in ("chain","relabel")}), 1)

    def test_census_and_reconstruction(self):
        before, after = read("census.json"), read("final-census.json")
        for items in (before, after):
            self.assertEqual([r["gbd"] for r in items], [r["gbd"] for r in cases()])
            self.assertEqual(tuple(r["family"] for r in items if "k" in r), TARGETS)
        self.assertEqual([r["k"] for r in before if "k" in r], [11,16,5])
        self.assertEqual([r["k"] for r in after if "k" in r], [11,16,50])
        proofs = {r["gbd"]: r for r in read("results.json")["records"] if "archive" in r}
        for item, total in zip([r for r in after if "k" in r], [46277,242466,1654649], strict=True):
            k, r = item["k"], item["r"]
            proof = proofs[item["gbd"]]
            self.assertEqual(item["support"], k*r)
            self.assertEqual(item["moves"], k*(k-1)//2)
            self.assertEqual(item["clauses"], item["m"]+(k-1)*(3*r-2))
            self.assertEqual(size(k, r, item["touched"]), (item["additions"],item["variables"]-item["n"]))
            for field in ("family","k","r","additions","touched","blocks_sha256","cnf_sha256"):
                self.assertEqual(item[field], proof[field])
            tail = (HERE/(item["family"]+".suffix.lrat")).read_bytes()
            self.assertEqual(item["prefix_bytes"]+len(tail), proof["proof_bytes"])
            self.assertEqual(item["additions"]+sum(s.split()[1]!=b"d" for s in tail.splitlines()), total)
            self.assertEqual(tail.splitlines()[-1].split()[1], b"0")

    def test_first_bit_and_roles(self):
        roles = read("roles.json")
        self.assertEqual((roles["blocks"],roles["width"],roles["clauses"]), (50,10,5705))
        self.assertEqual(roles["choices"], [-5,-6,-7,-8,-9])
        self.assertEqual(roles["colours"], [1,2,3,4])
        item = next(r for r in read("final-census.json") if r["gbd"] == roles["gbd"])
        self.assertEqual(item["blocks_sha256"], roles["blocks_sha256"])
        rows = read("first.json")
        self.assertEqual([(r["family"],r["seed"]) for r in rows],
                         [(f,s) for s in range(3) for f in TARGETS])
        for r in rows:
            self.assertEqual(r["status"], "UNSAT" if r["family"] == TARGETS[-1] else "TIMEOUT")

    def test_role_map_rejects_missing_or_changed_clauses(self):
        _, rows = expanded(5,3)
        blocks = [[-16-j,21+j*2,22+j*2,-1-j,-6-j,-11-j] for j in range(5)]
        self.assertEqual(identify(rows,blocks)["choices"], [-3,-4,-5])
        for bad in (rows[:-1], rows+[rows[0]], [[-x for x in rows[0]],*rows[1:]]):
            with self.assertRaises(ValueError):
                identify(bad,blocks)
