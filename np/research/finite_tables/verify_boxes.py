"""Search for fixed-factor size improvements over the exact four-port layouts."""

from functools import cache
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import time

from np.optimality.memory import limit_memory, peak_memory
from .box_frontier import candidates, check_layout, frontier
from .ternary_tables import audit as check_ternary


def find_layout(domains, relation, boxes, factor, label_budget, tuple_budget):
    incidence = tuple(tuple(i for i, b in enumerate(boxes) if p in b.rows)
                      for p in range(len(relation)))
    max_volume = max(map(lambda b: len(b.rows), boxes))
    width = len(domains)

    @cache
    def solve(remaining, labels, entries):
        missing = tuple(i for i, count in enumerate(remaining) if count)
        if not missing:
            return ()
        if labels <= 0 or entries < width or sum(remaining) > max_volume*labels:
            return None
        groups = []
        for i in missing:
            eligible = tuple(j for j in incidence[i]
                             if boxes[j].tuple_count <= entries
                             and all(remaining[p] for p in boxes[j].rows))
            if not eligible:
                return None
            groups.append((len(eligible), -remaining[i], eligible))
        _, _, options = min(groups)
        for j in options:
            box = boxes[j]
            changed = list(remaining)
            for p in box.rows:
                changed[p] -= 1
            result = solve(tuple(changed), labels-1, entries-box.tuple_count)
            if result is not None:
                return (j, *result)
        return None

    found = solve((factor,)*len(relation), label_budget, tuple_budget)
    solve.cache_clear()
    return None if found is None else tuple(boxes[j].support for j in found)


def audit():
    started = time.perf_counter()
    memory = limit_memory(175)
    here = Path(__file__).resolve().parent
    root = here.parents[2]
    domains = ((0, 1),)*4
    universe = tuple(product(*domains))
    proof_cases = pruned = 0
    decision_gains, gains = 0, []
    first_decision_gain = None
    checked = 0
    for mask in range(1 << len(universe)):
        relation = tuple(w for j,w in enumerate(universe) if mask & (1 << j))
        exact = frontier(domains, relation, factor=1)
        decision = frontier(domains, relation)
        assert len(exact) == len(decision) == 1
        for q, solutions in ((None, decision), (1, exact)):
            for size, layout in solutions.items():
                check_layout(domains, relation, size, layout, q)
                checked += 1
        if set(exact) == set(decision):
            continue
        decision_gains += 1
        if first_decision_gain is None:
            first_decision_gain = dict(mask=mask, decision=list(decision), exact=list(exact))
        (minimum_labels, minimum_entries), = exact.keys()
        # A genuine size improvement has strictly fewer labels or
        # strictly fewer tuples. Each nonempty box costs at least four.
        max_labels = max(minimum_labels-1, (minimum_entries-1)//4)
        boxes = tuple(candidates(domains, relation))
        max_volume = max(len(b.rows) for b in boxes)
        for q in range(2, max_labels+1):
            lower = (q*len(relation)+max_volume-1)//max_volume
            if lower > max_labels or (lower >= minimum_labels and 4*lower >= minimum_entries):
                pruned += 1
                continue
            proof_cases += 1
            budgets = ((minimum_labels-1,8*(minimum_labels-1)),
                       ((minimum_entries-1)//4,minimum_entries-1))
            for labels, entries in budgets:
                if lower > labels:
                    continue
                found = find_layout(domains, relation, boxes, q, labels, entries)
                if found is not None:
                    point = (len(found),sum(len(v) for b in found for v in b))
                    check_layout(domains,relation,point,found,q)
                    gains.append(dict(mask=mask,factor=q,cost=point,exact=(minimum_labels,minimum_entries)))
                    break
    assert checked == 131072 and decision_gains == 1796 and proof_cases == 1212 and pruned == 5992
    assert first_decision_gain == dict(mask=855, decision=[(2, 12)], exact=[(3, 15)])
    assert not gains
    candidate = check_ternary()
    files = tuple(here / name for name in ("box_frontier.py", "ternary_tables.py", "verify_boxes.py",
                                          "check_hidden_tables.py"))
    files += (root / "np/families/csp.py", root / "np/transforms/constraints.py")
    report = dict(successful=True, scope="All four named Boolean ports, one hidden variable",
                  boolean_relations=1<<len(universe), decision_exact_layouts_checked=checked,
                  decision_gains=decision_gains, first_decision_gain=first_decision_gain,
                  strict_factor_searches=proof_cases, volume_pruned=pruned, strict_factor_gains=gains,
                  ternary_prototype=candidate, memory=memory, peak_job_commit_bytes=peak_memory(),
                  elapsed_seconds=time.perf_counter()-started,
                  sha256={p.relative_to(root).as_posix(): sha256(p.read_bytes()).hexdigest() for p in files})
    (here / "box_verification.json").write_text(json.dumps(report,indent=2)+"\n", encoding="utf-8")
    print({k:v for k,v in report.items() if k!='sha256'})


if __name__ == "__main__":
    audit()
