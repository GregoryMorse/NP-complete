"""Verify the all-label phase-anchor minimum and audit its Lean components."""

import json
from functools import lru_cache
from itertools import combinations
from pathlib import Path

from np.optimality.memory import limit_memory, peak_memory
from np.research.lean_checked_replay import checked_build


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
THEOREMS = ('NPFormal.PositiveNaeUnique.flipped_mono', 'NPFormal.PositiveNaeUnique.variable_lower',
            'NPFormal.PositiveNaeUnique.phase_locked', 'NPFormal.PositiveNaeAnchor.opposite_pins_need_five',
            'NPFormal.PositiveNaeAnchor.phase_minimum')


def cover_certificate(labels, small_color, budget):
    """Exhaust minimum-minority choices, then check residual covering."""
    designated = (1 << small_color) - 1
    universe = tuple(w for w in range(1, 1 << labels, 2) if w != designated)
    remaining = (1 << len(universe)) - 1
    owners = [[] for _ in range(labels)]
    masks = []
    for edge in combinations(range(labels), 3):
        support = sum(1 << v for v in edge)
        side = support & designated
        if side in (0, support):
            continue
        minority = side if side.bit_count() == 1 else support ^ side
        killed = sum(1 << i for i,w in enumerate(universe) if w & support in (0, support))
        owners[minority.bit_length() - 1].append(killed)
        masks.append(killed)
    # Each candidate rejects only the single flip of its minority
    # vertex. A cover contains one of these choices for every vertex.
    owners.sort(key=len)

    @lru_cache(maxsize=60_000)
    def cover(mask, available):
        if not mask or not available:
            return not mask
        uncovered = [i for i in range(len(universe)) if mask & (1 << i)]
        pivot = min(uncovered, key=lambda i: sum(bool(s & (1 << i)) for s in masks))
        return any(cover(mask & ~s, available - 1) for s in masks if s & (1 << pivot))

    calls = 0

    def choose(i, mask):
        nonlocal calls
        calls += 1
        if i == labels:
            return cover(mask, budget - labels)
        return any(choose(i + 1, mask & ~s) for s in owners[i])

    found = budget >= labels and choose(0, remaining)
    return dict(labels=labels, small_color=small_color, eligible=len(masks), choices=calls,
                cover_subproblems=cover.cache_info().misses, feasible=found)


def exhaustive():
    cases = [cover_certificate(n, p, 8) for n in range(2, 9) for p in range(1, n // 2 + 1)]
    assert all(not c['feasible'] for c in cases)
    attained = cover_certificate(5, 2, 9)
    assert attained['feasible']
    return dict(excluded_cases=cases, attained=attained)


def main():
    memory = limit_memory(1450)
    with checked_build(
        ROOT, modules=('PositiveNaeUnique',), local_roots=(HERE, ROOT/'research'/'triples'),
        inputs=('research/nae_reverse/verify_anchor_minimum.py', 'research/nae_reverse/POSITIVE_ANCHOR.md'),
        receipts=(), namespace='PositiveNaeAnchorAudit', generated='import PositiveNaeUnique\n',
        declarations=THEOREMS,
    ) as (_, metadata):
        replay = exhaustive()
        report = dict(successful=True, proven_lean_components=list(THEOREMS),
                      finite_exclusion_kernel_checked=False, replay=replay,
                      memory=memory, peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT / 'results/nae-positive-anchor-lean.json').write_text(
        json.dumps(report, indent=2, sort_keys=True) + '\n', encoding='utf-8',
    )
    print(f"Checked {len(replay['excluded_cases'])} phase-anchor exclusion cases and {len(THEOREMS)} Lean declarations.",
          flush=True)


if __name__ == '__main__':
    main()
