"""Validation shared by a stock backend, two frontend releases and a budget control."""
from hashlib import sha256
import json
from math import isfinite

from np.benchmarks.atlas26.report import MISSES, SHA, won
from np.benchmarks.atlas33.audit import digest, front, hit, require


class Panel:
    def __init__(self, root, old, new, engines):
        self.root, self.old, self.new, self.engines = root, old, new, engines
        self.arms = tuple(p+b for p in ("", old+"-", new+"-") for b in engines)
        self.off = new+"-off"
        self.all = self.arms + (self.off,)

    def read(self, name):
        return json.loads((self.root/(name+".json")).read_bytes())

    def extension(self, trial):
        stage = front(trial)
        keys = [k for k in stage["stats"] if k.endswith("_extension")] if stage else []
        if not keys:
            return None
        require(len(keys) == 1 and stage["stats"][keys[0]] == 1, "invalid deadline markers")
        name = keys[0].removesuffix("_extension")
        require(name == "planning" or
                (name in ("binary", "support") and trial["arm"] != self.off),
                "extension on wrong configuration")
        return name

    def validate(self, cases, plan, records):
        by = {}
        for trial in records:
            i, arm = trial["index"], trial["arm"]
            require(type(i) is int and 0 <= i < len(cases) and arm in self.all and (arm, i) not in by
                    and trial["cpu"] == 32+i%32 and trial["gbd"] == cases[i]["gbd"]
                    and trial["peak"] > 0, "invalid or duplicate trial")
            ver, _, backend = arm.rpartition("-")
            stages = trial["stages"]
            expected = (["front"] if ver else []) + ([backend] if arm != self.off else [])
            require((arm == self.off or plan["arms"][arm] == [ver, backend, "binary-drop"])
                    and [s["engine"] for s in stages] == expected[:len(stages)], "incorrect route")
            for stage in stages:
                require(isfinite(stage["seconds"]) and stage["seconds"] >= 0, "bad stage timing")
            require(all(s["status"] in ("UNKNOWN", "TIMEOUT") for s in stages[:-1]),
                    "fallback after decision")
            self.extension(trial)
            status = trial["status"]
            if won(trial):
                require(stages and stages[-1]["status"] == status and trial["engine"] == stages[-1]["engine"]
                        and 0 <= sum(s["seconds"] for s in stages) <= trial["seconds"] <= plan["seconds"]
                        and 0 <= trial["check_seconds"] < float("inf"), "answer or timing mismatch")
                require(cases[i]["result"] == status.lower(), "contradictory answers")
                for s in stages:
                    require(s["proof_mode"] == ("text" if s["engine"] == "front" else "binary-drop"),
                            "unexpected proof policy")
                cert = "LRAT" if trial["engine"] in ("front", "cadical") else "DRAT"
                require(trial["certificate"] == ("model" if status == "SAT" else cert),
                        "wrong certificate")
                if status == "UNSAT":
                    require(trial["trace_bytes"] > 0 and SHA.fullmatch(trial["proof_sha256"])
                            and trial["binary"] == (trial["engine"] != "front"), "invalid proof metadata")
            else:
                require(status in MISSES, "unsupported trial status")
            by[arm, i] = trial
        require(len(by) == len(cases)*len(self.all), "incomplete trial matrix")
        return by

    def records(self, cases, plan, receipts):
        records = []
        for shard, indices in enumerate(plan["shards"]):
            name = f"measurements{shard}"
            require(digest(self.root/(name+".json")) == receipts[name], "measurement digest")
            data = self.read(name)
            require(data["shard"] == shard and data["lock"] == digest(self.root/f"inputs{shard}.json")
                    and data["elapsed"] > 0, "wrong measurement receipt")
            order = [(i, arm) for i in indices for arm in sorted(self.all, key=lambda a:
                     sha256((cases[i]["gbd"]+"/"+a).encode()).digest())]
            require(order == [(r["index"], r["arm"]) for r in data["trials"]], "trial order changed")
            records.extend(data["trials"])
        return records

    def audit_replay(self, cases, plan, by):
        for shard, indices in enumerate(plan["shards"]):
            replay = self.read(f"replay{shard}")
            require(replay["measurements"] == digest(self.root/f"measurements{shard}.json"), "replay receipt")
            expected = [i for i in indices if any(hit(by[a, i]) for a in self.all)]
            for i, row in zip(expected, replay["records"], strict=True):
                require(row["index"] == i and row["gbd"] == cases[i]["gbd"], "wrong replay ID")
                for ver in (self.new, self.old):
                    ans = row[ver]
                    for arm in self.all:
                        t = by[arm, i]
                        if arm.startswith(ver+"-") and hit(t):
                            require(ans["status"] == t["status"] and ans.get("proof") == t.get("proof_sha256")
                                    and ans.get("size") == t.get("trace_bytes"), "replay did not match")
                    if ans["status"] in ("UNKNOWN", "TIMEOUT"):
                        continue
                    require(ans["status"].lower() == cases[i]["result"], "unscored disagreement")
                    if ans["status"] == "SAT":
                        require(len(bytes.fromhex(ans["assignment_le"])) == (cases[i]["n"]+7)//8,
                                "incomplete replay model")
                    elif "duplicate_of" in ans:
                        require(ver == self.old and ans["duplicate_of"] == self.new
                                and row[self.new]["proof"] == ans["proof"] and row[self.new]["size"] == ans["size"], "different replay proof")
                    else:
                        require(ans["strict"]["rup"] > 0 and SHA.fullmatch(ans["proof"]), "missing replay")
