"""Recompute the paired comparisons and fixed-work diagnostics without any solver."""
from hashlib import sha256
import json
from pathlib import Path
from statistics import median

from .controls import plan_for
from .experiment import ARMS, BASEBALL, LIMITS, SEEDS

HERE = Path(__file__).parent


def read(name, digest=None):
    raw = (HERE / (name + ".json")).read_bytes()
    if digest and digest != sha256(raw).hexdigest():
        raise ValueError(f"{name} digest mismatch")
    return json.loads(raw)


def index(plan, records):
    result = {}
    for t, r in zip(plan, records, strict=True):
        key = (t["case"], t["arm"], t["cutoff"], t["seed"])
        if t["id"] != r["id"] or key in result:
            raise ValueError("unmatched trial")
        if r["exit"] not in (0, 10) or (r["exit"] == 10) != ("assignment" in r):
            raise ValueError("unverified result")
        result[key] = r
    return result


def data():
    follow = read("controls")
    main = read("records", follow["primary"])
    m = read("manifest", main["manifest"])
    return m, index(m["plan"], main["records"]), index(plan_for(m), follow["records"])


def scored(inputs, rows, key, charge=False):
    k, arm, limit, seed = key
    r = rows[key]
    seconds = r["wall_s"]
    if charge:
        item = inputs[k]
        if arm != "raw":
            seconds += item["preprocess_s"]
        if arm not in ("raw", "base"):
            seconds += item["audit_s"] + r["replay_s"] + item["arms"][arm]["append_s"]
    return r["exit"] == 10 and seconds <= limit


def pairs(inputs, rows, k, arm, control, limit, charge=False):
    wins = losses = 0
    for seed in SEEDS:
        a, b = [scored(inputs, rows, (k, name, limit, seed), charge)
                for name in (arm, control)]
        wins += a and not b
        losses += b and not a
    return wins, losses


def qualifies(inputs, rows, k, arm):
    """Freeze each comparison separately. Charging preparation must preserve every long win."""
    for control in ARMS[k]:
        if control in ("units", "full"):
            continue
        w, l = pairs(inputs, rows, k, arm, control, 60)
        if w < l:
            return False
        w, l = pairs(inputs, rows, k, arm, control, 300)
        if w < 2 or l:
            return False
        for seed in SEEDS:
            treatment = k, arm, 300, seed
            if (scored(inputs, rows, treatment)
                    and not scored(inputs, rows, (k, control, 300, seed))
                    and not scored(inputs, rows, treatment, True)):
                return False
    return True


def common(rows, k, trial, control, seconds=300):
    """Report conflicts only for pairs completing both searches within budget."""
    pairs = []
    for seed in SEEDS:
        a, b = [rows[k, arm, seconds, seed] for arm in (trial, control)]
        if all(r["exit"] == 10 and r["wall_s"] <= seconds for r in (a, b)):
            pairs.append((a, b))
    return pairs


def compare(rows):
    for k, arms in ARMS.items():
        for trial in ("units", "full"):
            if trial not in arms:
                continue
            control = "units" if trial == "full" and "units" in arms else "base"
            matched = common(rows, k, trial, control)
            if not matched:
                continue
            print(k, trial, "/", control, len(matched), "joint solves")
            for key in ("wall_s", "conflicts"):
                a, b = [sum(pair[i][key] for pair in matched) for i in (0, 1)]
                print(key, round(a, 2), round(b, 2),
                      "lower on", sum(x[key] < y[key] for x, y in matched), "seeds")


def main():
    m, rows, controls = data()
    inputs = m["inputs"]
    print("case arm    solved60 solved300 conflicts60 conflicts300 replay_ms passes")
    for k, arms in ARMS.items():
        for arm in arms:
            samples = [[(k, arm, limit, seed) for seed in SEEDS] for limit in LIMITS]
            scores = [sum(scored(inputs, rows, key) for key in group) for group in samples]
            conflicts = [median(rows[key]["conflicts"] for key in group) for group in samples]
            replay = median(rows[key]["replay_s"] for group in samples for key in group)
            gate = qualifies(inputs, rows, k, arm) if arm in ("units", "full") else "-"
            print(k, arm.ljust(6), *scores, *conflicts, round(1000 * replay, 2), gate)
    compare(rows)
    print("Secondary controls, medians. Conflicts, decisions, propagations, CPU seconds.")
    for k, arms in ARMS.items():
        for arm in arms:
            group = [controls[k, arm, 60, seed] for seed in SEEDS]
            print(k, arm.ljust(6), *(median(r[key] for r in group) for key in
                                      ("conflicts", "decisions", "propagations")),
                  round(median(r["cpu_s"] for r in group), 3))
        if k != BASEBALL:
            comparisons = [("replay", "base")]
            if "units" in arms:
                comparisons.extend([("units", "base"), ("full", "units")])
            else:
                comparisons.append(("full", "base"))
            for a, b in comparisons:
                for field in ("decisions", "propagations", "cpu_s"):
                    ratios = [controls[k, a, 60, s][field] / controls[k, b, 60, s][field]
                              for s in SEEDS]
                    print(k, a, "/", b, field, "median", round(median(ratios), 4))


if __name__ == "__main__":
    main()
