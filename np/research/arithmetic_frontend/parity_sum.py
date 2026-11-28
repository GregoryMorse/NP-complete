"""Independent finite four-port parity / 2-CNF slice census.

This is a complete tiny semantic calculation, not a proof of unrestricted
word-addition optimality. Canonical raw ternary clauses of a one-helper parity
gadget restrict to binary rows in each helper slice. NPFormal.ParityBounds
separately proves the ordinary-CNF bridge, counts and minimum-helper bounds.
"""
from collections import Counter, deque
import hashlib
from itertools import combinations, product
import json
from pathlib import Path


def calculate():
    full = (1 << 16)-1
    parity = sum(1 << u for u in range(16) if u.bit_count() % 2 == 0)
    rows = [()] + [(s*(i+1),) for i in range(4) for s in (-1, 1)]
    rows += [(a*(i+1), b*(j+1)) for i, j in combinations(range(4), 2)
             for a, b in product((-1, 1), repeat=2)]
    masks = [sum(1 << u for u in range(16)
                 if any(bool(u >> (abs(lit)-1) & 1) == (lit > 0) for lit in row)) for row in rows]
    worlds = [u for u in range(16) if parity >> u & 1]
    representable = []
    for selection in range(256):
        mask = sum(1 << u for k, u in enumerate(worlds) if selection >> k & 1)
        hull = full
        for clause in masks:
            if mask & ~clause == 0:
                hull &= clause
        if hull == mask:
            representable.append(mask)

    queue = deque([full])
    distance = {full: 0}
    while queue:
        mask = queue.popleft()
        for clause in masks:
            following = mask & clause
            if following not in distance:
                distance[following] = distance[mask]+1
                queue.append(following)
    parity_relations = sorted(mask for mask in distance if mask & ~parity == 0)
    if parity_relations != sorted(representable):
        raise AssertionError('hull and intersection-closure censuses disagree')
    maximal = [mask for mask in representable if mask.bit_count() == 4]
    return dict(schema_version=1, evidence='independent_finite_census',
                boundary_bits=4, parity_mask=parity, canonical_binary_rows=[list(row) for row in rows],
                clause_truth_masks=masks, all_binary_relations=len(distance), parity_subrelations=len(representable),
                parity_cardinality_histogram={str(k): v for k, v in sorted(Counter(map(int.bit_count, representable)).items())},
                maximum_parity_subrelation_size=max(map(int.bit_count, representable)),
                maximal_relations=[dict(mask=mask, minimum_clauses=distance[mask]) for mask in maximal],
                complementary_splits=[[mask, parity ^ mask] for mask in maximal if mask < parity ^ mask
                                      and parity ^ mask in maximal],
                distance_census_sha256=hashlib.sha256(json.dumps(sorted(distance.items())).encode()).hexdigest(),
                scope='All canonical width-at-most-two CNFs on exactly four retained Boolean coordinates, including empty clauses and conjunctions. No arbitrary-width, extra-helper, nonlocal decoder or whole-word optimum is established.')


def main():
    from np.optimality.memory import limit_memory, peak_memory
    memory = limit_memory(150)
    result = calculate()
    result.update(memory=memory, peak_job_commit_bytes=peak_memory(),
                  source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    Path(__file__).with_suffix('.json').write_text(json.dumps(result, indent=2)+'\n', encoding='utf-8')
    print(json.dumps({key: result[key] for key in ('evidence', 'all_binary_relations', 'parity_subrelations',
          'maximum_parity_subrelation_size', 'maximal_relations', 'complementary_splits', 'peak_job_commit_bytes')}, indent=2))


if __name__ == '__main__':
    main()
