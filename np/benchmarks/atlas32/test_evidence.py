"""Offline checks for the matched design, witness lift and decision rule."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from .collect import check, extend, model
from .experiment import (ARMS, BASEBALL, CADICAL, CELLULAR, CYCLE, FLAGS, GATE,
                         HERE as PREVIOUS, LIMITS, SEEDS, SOLVE, append, cases,
                         metadata, replay, schedule, statistics, targets)
from .report import HERE, data, index, qualifies, read, scored

LOCK = {
    "controls": "3aa7010b499d39119e4a684acafb08251509f9bbebec9e2289c87e5fc4a5fb63",
    "timers": "0f016ff404abdc9d32ded337a1a0fd386433397295d2f67c671940bc271fdcfb",
}
MANIFEST = "a8bf58b6e471c28e90f234d8a7638d1cf99690369627e25feae7c461af6ee89a"


class Protocol(unittest.TestCase):
    def test_schedule(self):
        plan = read("manifest", MANIFEST)
        self.assertEqual(plan["gate"], GATE)
        self.assertEqual(plan["runner"], sha256((HERE/"experiment.py").read_bytes()).hexdigest())
        self.assertEqual(plan["plan"], list(schedule([range(32), range(32, 64)])))
        self.assertEqual((plan["preprocess"], plan["solve"]), (FLAGS, SOLVE))
        for seconds in LIMITS:
            wave = [t for t in plan["plan"] if t["cutoff"] == seconds]
            self.assertEqual(len(wave), 48)
            self.assertEqual(len({t["cpu"] for t in wave}), len(wave))
            self.assertLess(sum(t["memory_mib"] for t in wave), 110*1024)
            for k, arms in ARMS.items():
                for seed in SEEDS:
                    group = [t for t in wave if t["case"] == k and t["seed"] == seed]
                    self.assertEqual({t["arm"] for t in group}, set(arms))
                    self.assertEqual(len({t["cpu"] // 32 for t in group}), 1)

    def test_controls_and_certificates(self):
        raw = {r["gbd"][:8]: r for r in cases()}
        after = json.loads((PREVIOUS/"after.json").read_bytes())
        residual = {t["gbd"][:8]: t.get("sha256") for t in after["trials"]}
        for k, item in read("manifest", MANIFEST)["inputs"].items():
            meta = metadata(k)
            self.assertEqual((raw[k]["result"], raw[k]["sha256"]), ("sat", item["raw"]))
            self.assertEqual(meta["prefix_sha256"], item["prefix"])
            self.assertEqual(meta["input"], item["raw"] if k == BASEBALL else residual[k])
            self.assertEqual(replay(k, meta), {BASEBALL: 14, CELLULAR: 65, CYCLE: 62}[k])
            arms = item["arms"]
            self.assertEqual(arms["base"], arms["replay"])
            self.assertEqual(arms["base"]["input"], meta["input"])
            if k != BASEBALL:
                self.assertEqual(arms["raw"]["input"], item["raw"])
                self.assertTrue(item["extension"])
            self.assertEqual(len({a["input"] for a in arms.values()}), len(arms)-1)
            for name, a in arms.items():
                self.assertEqual((a["units"], a["binaries"]), tuple(
                    sum(len(r) == size for r in targets(k, name)) for size in (1, 2)))

    def test_scoring(self):
        k = BASEBALL
        inputs = read("manifest")["inputs"]
        rows = {(k, a, t, s): dict(exit=0, wall_s=t, replay_s=0)
                for t in LIMITS for s in SEEDS for a in ARMS[k]}
        def gate():
            return qualifies(inputs, rows, k, "units")
        for s in (0, 1):
            self.assertFalse(gate())
            rows[k, "units", 300, s].update(exit=10, wall_s=290)
        self.assertTrue(gate())
        rows[k, "units", 300, 0].update(wall_s=299.99)
        self.assertFalse(gate())  # would miss when the offline work is charged
        rows[k, "units", 300, 0].update(wall_s=290)
        rows[k, "replay", 60, 2].update(exit=10, wall_s=55)
        self.assertFalse(gate())
        rows[k, "units", 60, 2].update(exit=10, wall_s=55)
        self.assertTrue(gate())
        rows[k, "base", 300, 3].update(exit=10, wall_s=240)
        self.assertFalse(gate())
        rows[k, "base", 300, 3].update(wall_s=300.01)
        self.assertTrue(gate())

    def test_corruption(self):
        t = read("manifest")["plan"][0]
        for records in ([], [dict(id="wrong")], [dict(id=t["id"], exit=10)]):
            with self.assertRaises(ValueError):
                index([t], records)
        self.assertEqual(statistics("c conflicts: 0   0.0\nc decisions: 5\n"),
                         dict(conflicts=0, decisions=5, propagations=None))


class Witness(unittest.TestCase):
    def test_files(self):
        with tempfile.TemporaryDirectory() as name:
            folder = Path(name)
            src, dst, wit, ext = (folder/n for n in ("in", "out", "sol", "ext"))
            src.write_bytes(b"p cnf 3 1\n3 0")
            append(src, dst, [[-1], [1, 2]])
            self.assertEqual(dst.read_bytes(), b"p cnf 3 3\n3 0\n-1 0\n1 2 0\n")
            wit.write_bytes(b"s SATISFIABLE\nv 1 -2\nv 3 0\n")
            values = model(wit, 3)
            check(src, values)
            with self.assertRaises(ValueError):
                check(dst, values)
            ext.write_bytes(b"-1 0 -1 0\n1 2 0 2 0\n")
            extend(ext, values)
            check(dst, values)
            for row in (b"1 -2 0", b"1 -1 3 0", b"1 2 3", b"1 2 3 0 1"):
                wit.write_bytes(b"s SATISFIABLE\nv " + row + b"\n")
                with self.assertRaises(ValueError):
                    model(wit, 3)

    @unittest.skipUnless(CADICAL.exists(), "build CaDiCaL for the end-to-end witness check")
    def test_native_extension(self):
        with tempfile.TemporaryDirectory() as name:
            folder = Path(name)
            src, dst, wit, ext = (folder/n for n in ("in.cnf", "out.cnf", "sol", "ext"))
            src.write_bytes(b"p cnf 5 5\n-1 0\n1 2 0\n-2 3 0\n4 5 0\n-4 -5 0\n")
            r = subprocess.run([CADICAL, *FLAGS, "-o", dst, "-e", ext, src],
                               capture_output=True, timeout=10)
            self.assertIn(r.returncode, (0, 10))
            self.assertTrue(ext.stat().st_size)
            r = subprocess.run([CADICAL, *SOLVE, "--seed=0", "-w", wit, dst],
                               capture_output=True, timeout=10)
            self.assertEqual(r.returncode, 10)
            values = model(wit, 5)
            check(dst, values)
            extend(ext, values)
            check(src, values)


class Results(unittest.TestCase):
    def test_artifacts(self):
        from .models import audit
        self.assertEqual(audit(HERE, False), 21)
        for file in ("controls", "timers"):
            read(file, LOCK[file])
        timers = read("timers")
        m, rows, secondary = data()
        self.assertEqual(len(rows), 96)
        self.assertEqual(len(secondary), 48)
        self.assertEqual({r["id"] for r in [*rows.values(), *secondary.values()]}, set(timers))
        for r in [*rows.values(), *secondary.values()]:
            self.assertTrue(all(r[k] >= 0 for k in ("decisions", "propagations", "conflicts")))
            self.assertGreater(timers[r["id"]]["real"], 0)
            self.assertGreater(r["cpu_s"], 0)
            self.assertGreater(r["rss_kib"], 0)
        self.assertEqual(sum(r["exit"] == 10 for r in rows.values()), 28)
        self.assertEqual(sum(timers[r["id"]]["real"] <= key[2] and r["exit"] == 10
                             for key, r in rows.items()), 28)

    def test_primary_scores(self):
        m, rows, _ = data()
        expected = {BASEBALL: [3, 3, 1], CELLULAR: [4, 4, 4, 4, 4], CYCLE: [0]*4}
        for charge in (False, True):
            for k, arms in ARMS.items():
                for limit in LIMITS:
                    totals = [sum(scored(m["inputs"], rows, (k, arm, limit, seed), charge)
                                  for seed in SEEDS) for arm in arms]
                    self.assertEqual(totals, expected[k] if limit == 300 else [0]*len(arms))
        for k, arms in ARMS.items():
            for arm in set(arms) & {"units", "full"}:
                self.assertFalse(qualifies(m["inputs"], rows, k, arm))
        self.assertEqual([sum(rows[CELLULAR, arm, 300, seed]["conflicts"] for seed in SEEDS)
                          for arm in ARMS[CELLULAR]],
                         [13228730, 11954036, 11954036, 12523253, 13388117])
        self.assertTrue(all(not r["conflicts"] and not r["decisions"]
                            for (k, _, limit, _), r in rows.items() if k == BASEBALL and limit == 60))

    def test_diagnostics(self):
        _, _, controls = data()
        for (k, arm, _, seed), r in controls.items():
            if k != BASEBALL:
                self.assertEqual(r["exit"], 0)
                self.assertTrue(250000 <= r["conflicts"] <= 250005)
                if arm == "replay":
                    for metric in ("decisions", "propagations"):
                        self.assertEqual(r[metric], controls[k, "base", 60, seed][metric])
            else:
                self.assertEqual(r["profile"].get("lucky", 0), 0)
                self.assertEqual(r["exit"], 0)
                self.assertGreater(r["conflicts"], 0)
