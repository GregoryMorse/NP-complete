"""Audit the retired panel and regenerate the matched timing table offline."""
from collections import Counter
import json
from statistics import median
import unittest

from .experiment import HERE, NEW, MISSES, VERSIONS, GI, sha

RECEIPT = "f0e2830077e85cea9ddba5f22a24896da482073964f1664bb53896b89fddc7b9"
SITES = {"0041051c":(4,65), "faea4b57":(4,90), "2dd4b14a":(8,160),
         "11564298":(8,170), "54ab5a53":(30,30), "cb950b9a":(5,50), "189e5991":(20,20)}


def read():
    return json.loads((HERE/"measurements.json").read_bytes())


def rows(record, version):
    return [t for t in record["timed"] if t["version"] == version]


def table():
    yield "| GBD | 3.0 hits | 3.1 hits | 3.0 ms | 3.1 ms | 3.1 check ms | 3.1 path | Additions |"
    yield "|---|---:|---:|---:|---:|---:|---|---:|"
    for key, record in read()["cases"].items():
        arms = [rows(record,v) for v in VERSIONS]
        counts = [str(sum(t["status"]=="UNSAT" for t in arm)) for arm in arms]
        times = [f'{1000*median(t["seconds"] for t in arm):.2f}' for arm in arms]
        checked = [t for t in arms[1] if "check" in t]
        data = ["-", "-", "-"]
        if checked:
            stats = checked[0]["stats"]
            data = [f'{1000*median(t["check"] for t in checked):.2f}', stats["path"],
                    f'{stats["proof_steps"]:,}']
        yield "| "+" | ".join([key,*counts,*times,*data])+" |"


class Evidence(unittest.TestCase):
    def test_pins(self):
        data = read()
        self.assertEqual(sha(HERE/"measurements.json"), RECEIPT)
        self.assertEqual(sha(HERE/"targets.json"), data["targets"])
        old = json.loads((HERE.parent/"atlas33/freeze.json").read_bytes())["binaries"]
        self.assertEqual(old["30"], data["binaries"]["old-front"])
        self.assertEqual(old["lrat"], data["binaries"]["checker"])
        cases = json.loads((HERE/"targets.json").read_bytes())
        self.assertEqual(len(cases), 18)
        self.assertEqual([c["gbd"][:8] for c in cases], list(data["cases"]))
        for case in cases:
            if case["gbd"][:8] in NEW | MISSES:
                self.assertTrue(any(case["sha256"] in (HERE.parent/f"atlas33/inputs{s}.json").read_text()
                                    for s in (0,1)))

    def test_proof_sizes(self):
        data = read()["cases"]
        counts = Counter()
        for key in NEW:
            new = data[key]
            stats = new["direct"]["stats"]
            strict = new["strict"]
            self.assertEqual(sum(strict[x] for x in ("rup","rat","pure")),stats["proof_steps"])
            counts.update(strict)
        self.assertEqual([counts[x] for x in ("rup","rat","pure")],[165569,177572,96502])
        for key,(p,n) in SITES.items():
            c,b = p-1,(p-1).bit_length()
            hall = (11*c**3-6*c*c-2*c)//3
            expected = n*p*b+2*n*c*b+p*c*(1+b)+c*(p*(p-1)//2)+n*p*c+n*p+p+hall
            stats = data[key]["direct"]["stats"]
            self.assertEqual((stats["activated"],stats["proof_steps"]), (p,expected))
        s = data["0fa86232"]["direct"]["stats"]
        self.assertEqual((s["omission"],s["capacity"],s["hall"]), (25,103,26))
        s = data["87ec32f7"]["direct"]["stats"]
        self.assertEqual((s["groups"],s["components"],s["implied"]), (242,240,459))

    def test_matched(self):
        data = read()["cases"]
        totals = Counter()
        for key,record in data.items():
            self.assertEqual([t["version"] for t in record["timed"]],
                             ["old","new","new","old","old","new"])
            for t in record["timed"]:
                self.assertGreater(t["seconds"],0)
                if t["status"]=="UNSAT":
                    totals[t["version"]]+=1
                    self.assertGreater(t["check"],0)
                    self.assertGreater(t["size"],0)
                    if t["version"]=="new":
                        self.assertEqual(t["digest"],record["direct"]["digest"])
                else:
                    self.assertIn(t["status"],{"TIMEOUT","UNKNOWN"})
                    self.assertNotIn("digest",t)
            if key in NEW:
                self.assertTrue(all(t["status"]=="UNKNOWN" for t in rows(record,"old")))
                self.assertTrue(all(t["status"]=="UNSAT" for t in rows(record,"new")))
        self.assertEqual(totals,dict(old=15,new=39))

    def test_support(self):
        data = read()["cases"]
        for key in GI:
            item = data[key]
            p,q = (item["probe"][v] for v in VERSIONS)
            self.assertEqual(p["closed"],q["closed"])
            self.assertEqual(p["closed"],key not in MISSES)
            if key in MISSES:
                self.assertTrue(p["ready"] and p["exhausted"])
                for v in VERSIONS:
                    for trial in rows(item,v):
                        self.assertEqual(bool(trial["stats"].get("support_extension")),
                                         item["probe"][v]["ready"])
                if q["ready"]:
                    self.assertEqual(q["residual"]["probes"],32)
                    self.assertGreater(q["residual"]["stalled"],12288)
                    self.assertFalse(q["exhausted"])
        for v,total in zip(VERSIONS,(12,6)):
            self.assertEqual(sum(t["stats"].get("support_extension",0) for k in MISSES
                                 for t in rows(data[k],v)),total)

    def test_table(self):
        self.assertIn("\n".join(table()),(HERE/"README.md").read_text(encoding="utf-8"))


if __name__=="__main__":
    print("\n".join(table()))
