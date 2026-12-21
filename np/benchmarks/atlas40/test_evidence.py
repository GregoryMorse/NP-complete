"""Validate the frozen scoring and graph-disjointness conditions."""
from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path
import unittest

from np.benchmarks.atlas39.test_evidence import check_archive
from np.native_sat.build import sha
from .generate import FAMILIES, graph, optimum

HERE = Path(__file__).parent


class Transfer(unittest.TestCase):
    def test_oracle(self):
        edges = list(combinations(range(5), 2))
        for mask in range(1<<len(edges)):
            adj = [pair for j,pair in enumerate(edges) if mask>>j&1]
            best = optimum(5,adj)
            self.assertTrue(all(i+1 not in best or j+1 not in best for i,j in adj))
            self.assertFalse(any(not set(combinations(c,2)).intersection(adj)
                                 for c in combinations(range(5),len(best)+1)))

    def test_graphs(self):
        cases = json.loads((HERE/"graphs40.json").read_bytes())["instances"]
        self.assertEqual(len(cases),64)
        self.assertEqual(len({c["sha256"] for c in cases}),64)
        signatures = set()
        for family, rep in product(FAMILIES,range(4)):
            seed,n,edges = graph(family,rep)
            self.assertNotIn(n,(256,512))
            counts = Counter(i for e in edges for i in e)
            signatures.add(tuple(sorted(counts[v] for v in range(n))))
            sat,unsat = [c for c in cases if c["seed"]==seed]
            self.assertEqual((sat["result"],unsat["result"]),("sat","unsat"))
            self.assertEqual(unsat["k"],sat["k"]+1)
            self.assertEqual(sat["best"],unsat["best"])
            pick = set(sat["best"])
            self.assertEqual(len(pick),sat["k"])
            self.assertTrue(pick <= set(range(1,n+1)))
            self.assertFalse(any(i+1 in pick and j+1 in pick for i,j in edges))
            for c in (sat,unsat):
                self.assertEqual((c["family"],c["vertices"],c["edges"]),(family,n,len(edges)))
        self.assertEqual(len(signatures),32)

    def test_score(self):
        d = json.loads((HERE/"results40.json").read_bytes())
        lock = HERE/"graphs40.json"
        cases = {c["gbd"]:c for c in json.loads(lock.read_bytes())["instances"]}
        self.assertEqual(d["manifest"],sha(lock))
        check_archive(self,d,cases)
        self.assertEqual(len(d["replay"]),30)
        rows = d["trials"]
        self.assertEqual(len(rows),128)
        self.assertEqual({(r["gbd"],r["arm"]) for r in rows},set(product(cases,("33","34"))))
        solved = {a:{t["gbd"] for t in rows if t["arm"]==a and t["status"]=="UNSAT"}
                  for a in ("33","34")}
        self.assertTrue(solved["33"] < solved["34"])
        self.assertEqual((len(solved["33"]),len(solved["34"])),(8,30))
        self.assertFalse(any(t["grants"] for t in rows))
        self.assertEqual({t["gbd"] for t in rows if t["path"]=="branch-hall"},
                         solved["34"]-solved["33"])
        self.assertEqual({(c["family"],c["vertices"]) for g,c in cases.items()
                          if c["result"]=="unsat" and g not in solved["34"]},
                         {("line",55),("line",78)})
