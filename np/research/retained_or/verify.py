"""Check emitted costs, complete small fibers, and large boundary profiles."""
from itertools import product
import hashlib
import json
from math import prod
from pathlib import Path

from np.model import CNF
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import cnf_to_3cnf
from np.research.retained_or.compiler import grid_reduce
from np.research.retained_or.grid import axis, build


MODES = ("decision", "exact", "strict")


def check_fields(gadget, target_width=3):
    k = gadget.arity
    lengths = [len(layout.choices) for layout in gadget.axes]
    cells = prod(lengths)
    h = sum(2 * length - 2 for length in lengths)
    m = cells + sum(4 * length - 6 for length in lengths)
    l = len(lengths) * cells + k + sum(9 * length - 14 for length in lengths)
    assert k <= cells < 2 * k and len(lengths) < target_width
    if gadget.mode != "decision":
        for j, length in enumerate(lengths):
            suffix = prod(lengths[j + 1:])
            complete, rest = divmod(k, length * suffix)
            early = complete * (length - 1) * suffix + min(rest, (length - 1) * suffix)
            m += early
            l += (j + 2) * early
    if gadget.mode == "strict":
        h += 1
    assert gadget.cnf.size.variables == k + h
    assert gadget.cnf.size.clauses == m and gadget.cnf.size.literals == l
    assert all(len(row) <= target_width for row in gadget.cnf.clauses)
    return [h, m, l]


def check_axes():
    worlds = 0
    for width in range(2, 9):
        layout = axis(1, width)
        cnf = CNF(layout.next_variable - 1, layout.clauses)
        observed = {w for w in product((False, True), repeat=cnf.nvars) if cnf.accepts(w)}
        assert observed == {layout.assignment(choice) for choice in range(width)}
        worlds += 2**cnf.nvars
    return worlds


def check_small(k, target_width=3):
    worlds = 0
    expected_counts = {"decision": k * 2**(k - 1), "exact": 2**k - 1, "strict": 2 * (2**k - 1)}
    for mode in MODES:
        choice = build(k, mode, target_width=target_width)
        check_fields(choice, target_width)
        images = set()
        for boundary in product((False, True), repeat=k):
            active = [i for i, present in enumerate(boundary) if present]
            if mode != "decision":
                active = active[:1]
            for port in active:
                for tag in ((False, True) if mode == "strict" else (False,)):
                    image = choice.extend(boundary, port, tag=tag)
                    assert image[:k] == boundary and choice.cnf.accepts(image)
                    images.add(image)
        observed = {w for w in product((False, True), repeat=choice.cnf.nvars) if choice.cnf.accepts(w)}
        assert observed == images and len(observed) == expected_counts[mode]
        worlds += 2**choice.cnf.nvars
    return worlds


def check_large(k, mode, target_width=3):
    gadget = build(k, mode, target_width=target_width)
    costs = check_fields(gadget, target_width)
    lengths = [len(layout.choices) for layout in gadget.axes]
    tag = (False,) if mode == "strict" else ()
    all_first = tuple(bit for layout in gadget.axes for bit in layout.assignment(0))
    assert not gadget.cnf.accepts((False,) * k + all_first + tag)
    for port in {0, lengths[-1] - 1, k // 2, k - 1}:
        boundary = tuple(i == port for i in range(k))
        expected = gadget.extend(boundary, port)
        assert gadget.cnf.accepts(expected)
        bad = tuple(not bit if i == k else bit for i, bit in enumerate(expected))
        assert not gadget.cnf.accepts(bad)
    boundary = (True,) * k
    assert gadget.cnf.accepts(gadget.extend(boundary, 0))
    if prod(lengths) > k:
        all_last = tuple(bit for layout in gadget.axes for bit in layout.assignment(len(layout.choices) - 1))
        assert not gadget.cnf.accepts(boundary + all_last + tag)
    return costs


def host_cases():
    cases = [CNF(0, ()), CNF(0, ((),)), CNF(3, ()), CNF(3, ((),))]
    cases.extend(CNF(2, (row,)) for row in product((-2, -1, 1, 2), repeat=4))
    all_eight = tuple(tuple(-i if mask & (1 << (i - 1)) else i for i in range(1, 4))
                      for mask in range(8))
    cases.extend((CNF(3, all_eight), CNF(3, all_eight[:7]),
                  CNF(4, ((1, -1, 1, -1), (1, 2, 2, -2, 3))),
                  CNF(2, ((1, 1, 2, 2), (-1, -1, -2, -2), (-1,))),
                  CNF(2, ((1, 1, 1, 1), (-1, -1, -1, -1)))))
    return cases


def check_hosts():
    cases = host_cases()
    target_worlds = 0
    for source in cases:
        for mode in MODES:
            reduced = grid_reduce(source, mode)
            assert reduced.target.is_3cnf and reduced.target.size == reduced.predicted_size
            images = set()
            for word in product((False, True), repeat=source.nvars):
                if not source.accepts(word):
                    continue
                if mode == "decision":
                    domains = [tuple(i for i, valid in enumerate(block.values(word)) if valid)
                               for block in reduced.blocks]
                    row_images = (reduced.lift(word, ports) for ports in product(*domains))
                else:
                    row_images = (reduced.lift(word, tag=tag)
                                  for tag in ((False, True) if mode == "strict" else (False,)))
                for image in row_images:
                    assert reduced.decode(image) == word
                    images.add(image)
            assert images == {w for w in product((False, True), repeat=reduced.target.nvars)
                              if reduced.target.accepts(w)}
            target_worlds += 2**reduced.target.nvars
    return dict(profiles=len(cases),target_worlds=target_worlds)


def main():
    memory = limit_memory(100)
    axis_worlds = check_axes()
    small_worlds = sum(check_small(k) for k in range(3, 9))
    larger = {str(k): {mode: check_large(k, mode) for mode in MODES}
              for k in (16, 17, 18, 31, 32, 33, 63, 64, 65, 100, 256, 1024, 4096)}
    prefix = cnf_to_3cnf(CNF(64, (tuple(range(1, 65)),))).target.size
    assert larger["64"]["exact"] == [28, 228, 588]
    assert [prefix.variables - 64, prefix.clauses, prefix.literals] == [61, 184, 430]
    beyond_three = {str(width): {"exhaustive_arity": k, "worlds": check_small(k, width),
                                 "wider_vectors": {mode: check_large(k * 4 + 1, mode, width) for mode in MODES}}
                    for width, k in ((4, 5), (5, 9), (6, 8))}
    hosts = check_hosts()
    folder = Path(__file__).resolve().parent
    result = dict(
        successful=True, canonical_admission=False, axis_worlds=axis_worlds,
        complete_arities=list(range(3, 9)), complete_target_worlds=small_worlds,
        wider_profiles=larger, wider_widths=beyond_three, hosts=hosts, memory=memory,
        peak_job_commit_bytes=peak_memory(),
        sha256={name: hashlib.sha256((folder / name).read_bytes()).hexdigest()
                for name in ("grid.py", "compiler.py", "verify.py", "README.md")},
    )
    (folder / "verification.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(f"{axis_worlds} axis worlds, {small_worlds} full target worlds, {len(larger) * len(MODES)} wider profiles")
    print(f"{hosts['profiles']} signed source CNFs, {hosts['target_worlds']} complete transformed worlds")
    print(f"{sum(row['worlds'] for row in beyond_three.values())} complete worlds at wider target widths")


if __name__ == "__main__":
    main()
