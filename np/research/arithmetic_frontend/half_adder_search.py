"""Complete tiny half-adder clause-cover search; finite evidence, not Lean proof."""
import hashlib
import json
import sys
from itertools import combinations, product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT.parent))
from np.model import CNF
from np.optimality.memory import limit_memory, peak_memory


def wanted(world):
    a, b, s, t = ((world >> i) & 1 for i in range(4))
    return a + b == s + 2 * t


def row_holds(row, world):
    return any(bool(world & (1 << (abs(lit) - 1))) == (lit > 0) for lit in row)


def optimum(rows, bad, *, occurrences_first):
    # A 0/1 subset DP, with a saved attaining subset. Both coordinate orders
    # are checked; no interrupted search or external solver status is used.
    states = [None] * (1 << len(bad))
    states[0] = (0, 0, ())
    for i, row in enumerate(rows):
        cover = sum(1 << j for j, w in enumerate(bad) if not row_holds(row, w))
        cost = (len(row), 1) if occurrences_first else (1, len(row))
        next_states = states.copy()
        for mask, old in enumerate(states):
            if old is None:
                continue
            target = mask | cover
            candidate = (old[0] + cost[0], old[1] + cost[1], old[2] + (i,))
            previous = next_states[target]
            if previous is None or candidate[:2] < previous[:2]:
                next_states[target] = candidate
        states = next_states
    best = states[-1]
    assert best is not None
    return best[:2], [rows[i] for i in best[2]]


def main():
    limit_memory(100)
    good = [w for w in range(16) if wanted(w)]
    bad = [w for w in range(16) if not wanted(w)]
    universe = [tuple(v * sign for v, sign in zip(vs, signs))
                for size in range(4) for vs in combinations(range(1, 5), size)
                for signs in product((-1, 1), repeat=size)]
    rows = [row for row in universe if all(row_holds(row, w) for w in good)]
    minimum_m, witness = optimum(rows, bad, occurrences_first=False)
    minimum_l, _ = optimum(rows, bad, occurrences_first=True)
    assert minimum_m == (6, 16) and minimum_l == (16, 6)
    source_models = exact_models = strict_models = 0
    for w in range(16):
        source_models += wanted(w)
        bits = tuple(bool(w & (1 << i)) for i in range(4))
        # Compare independent native CNF evaluation with bit-mask search.
        accepted = CNF(4, tuple(witness)).accepts(bits)
        assert accepted == wanted(w)
        exact_models += accepted
        for tag in (False, True):
            accepted_strict = CNF(5, tuple(witness)).accepts(bits + (tag,))
            assert accepted_strict == wanted(w)
            strict_models += accepted_strict
    assert (source_models, exact_models, strict_models) == (4, 4, 8)
    report = dict(status='finite_exhaustive_evidence_not_lean_verified',
        scope='Four distinct retained half-adder ports A,B,S,T; no private helper, raw width at most three after ordinary clause normalization. Not an unrestricted transformation or whole-word optimum.',
        relation='A+B=S+2T', maximum_width=3, normalized_clauses=len(universe),
        admissible_clauses=len(rows), negative_worlds=len(bad), dp_masks=1 << len(bad),
        minimum_clauses=minimum_m[0], minimum_occurrences=minimum_l[0],
        attaining_rows=witness, exact_vector=[4, 6, 16], strict_reference_vector=[5, 6, 16],
        ordinary_counts=dict(source=source_models, exact=exact_models, division=strict_models),
        division_factor=2, production_admission=False,
        novelty='six-clause/sixteen-occurrence construction is established prior art; formal minimum proof pending',
        prior_art=dict(author='Victor Khomenko',year=2004,report='CS-TR-841',
            title='Computing Shortest Violation Traces in Model Checking Based on Petri Net Unfoldings and SAT',
            url='https://www.cs.ncl.ac.uk/publications/trs/papers/841.pdf',
            review='Official report catalogue and indexed primary-paper arithmetic-cell passage checked; full PDF fetch unavailable.'),
        remaining='Kernel-checked raw-clause bridge/lower bounds, generic signed/aliased cell proof, framing and word specialization; prior-art comparison. The division reference is dominated by exact.',
        source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        dependencies_sha256={'model.py':hashlib.sha256((ROOT/'model.py').read_bytes()).hexdigest()},
        memory_limit_bytes=100000000, peak_job_commit_bytes=peak_memory())
    Path(__file__).with_name('half_adder_candidate.json').write_text(
        json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
