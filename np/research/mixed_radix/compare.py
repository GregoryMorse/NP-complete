"""Exhaustive small comparisons and coefficient dominance checks for mixed radix."""

from fractions import Fraction
from itertools import permutations, product
import hashlib
import json
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))

from mixed_radix import make_plan
from np.formal.check_sat_subset_sum import cases
from np.model import CNF
from np.optimality.memory import limit_memory, peak_memory
from np.transforms.numeric import sat_sum_data, sat_to_subset_sum, sum_to_partition


def worlds(width):
    return product((False, True), repeat=width)


def ordering_profiles(problem):
    def target_fill(row):
        k = len(row)
        capacity = 1 << (k - 1).bit_length()
        return Fraction(capacity, k + capacity - 1)

    sorted_rows = tuple(sorted(problem.clauses, key=target_fill, reverse=True))
    sorted_target = make_plan(CNF(problem.nvars, sorted_rows)).target.target
    cost_vectors = set()
    orders = set(permutations(problem.clauses))
    for clauses in orders:
        target = make_plan(CNF(problem.nvars, clauses)).target
        assert sorted_target <= target.target
        partition = sum_to_partition(target).target
        assert partition.item_bits == target.item_bits
        assert partition.items[0] < max(target.items) <= target.target
        cost_vectors.add((target.item_bits, target.target_bits))
    minima = tuple(map(min, zip(*cost_vectors)))
    assert minima in cost_vectors
    return len(orders)


def main():
    start = time.monotonic()
    memory = limit_memory(100)
    stats = dict(profiles=0, source_worlds=0, target_worlds=0, subset_payload_savings=0,
                 fewer_items=0, partition_preconditions=0, partition_payload_savings=0,
                 partition_complete_profiles=0, partition_target_worlds=0,
                 strict_positive_controls=0, zero_count_controls=0)
    orderings = dict(profiles=0, permutation_checks=0)
    for n, clauses in cases():
        p = CNF(n, clauses)
        if n and 0 < len(clauses) <= 5 and all(clauses):
            orderings['profiles'] += 1
            orderings['permutation_checks'] += ordering_profiles(p)
        plan = make_plan(p)
        new = plan.target
        old = sat_to_subset_sum(p).target
        _, _, old_q, old_base = sat_sum_data(p)
        assert len(new.items) == 2*n + sum(d.slack_bits for d in plan.digits)
        assert all(a <= b for a, b in zip(new.items[:2*n], old.items[:2*n]))
        offset = 2*n
        for j, (row, d) in enumerate(zip(clauses, plan.digits)):
            assert d.place <= old_base**j
            assert d.slack_bits <= old_q
            for bit in range(d.slack_bits):
                assert new.items[offset+bit] <= old.items[2*n+j*old_q+bit]
            offset += d.slack_bits
        assert new.target <= old.target
        assert new.item_bits <= old.item_bits and new.target_bits <= old.target_bits
        assert len(new.items) <= len(old.items)
        stats['profiles'] += 1
        stats['fewer_items'] += len(new.items) < len(old.items)
        stats['subset_payload_savings'] += new.parameters['integer_payload_bits'] < old.parameters['integer_payload_bits']
        if n <= 8:
            images = set()
            for source in worlds(n):
                if p.accepts(source):
                    witness = plan.encode(source)
                    assert new.accepts(witness) and plan.decode(witness) == source
                    images.add(witness)
                stats['source_worlds'] += 1
            if len(new.items)<=12:
                answers = set()
                for witness in worlds(len(new.items)):
                    if new.accepts(witness):
                        source = plan.decode(witness)
                        assert p.accepts(source) and plan.encode(source) == witness
                        answers.add(witness)
                    stats['target_worlds'] += 1
                assert answers == images
        if clauses and n:
            # Both instances fall on the positive high-anchor branch.
            assert sum(new.items) < 2*new.target and new.target <= sum(new.items)
            partition = sum_to_partition(new)
            a = partition.target
            b = sum_to_partition(old).target
            assert a.items[0] == sum((d.capacity+1-len(row))*d.place
                for row,d in zip(clauses,plan.digits))
            assert a.items[0] <= b.items[0]
            assert len(a.items) <= len(b.items) and a.item_bits <= b.item_bits
            stats['partition_preconditions'] += 1
            stats['partition_payload_savings'] += a.parameters['integer_payload_bits'] < b.parameters['integer_payload_bits']
            if n <= 8 and len(a.items) <= 12:
                normalized = {partition.encode(w) for w in images}
                raw = set()
                for witness in worlds(len(a.items)):
                    selected = sum(value for value, keep in zip(a.items, witness) if keep)
                    if 2*selected == sum(a.items):
                        raw.add(witness)
                    assert a.accepts(witness) == (witness in normalized)
                    if witness in normalized:
                        middle = partition.decode(witness)
                        assert middle in images and partition.encode(middle) == witness
                    stats['partition_target_worlds'] += 1
                assert raw == normalized | {tuple(not b for b in w) for w in normalized}
                assert len(raw) == 2*len(images) and len(raw)//2 == len(images)
                if images:
                    stats['strict_positive_controls'] += 1
                    assert len(raw) > len(images)
                else:
                    stats['zero_count_controls'] += 1
                stats['partition_complete_profiles'] += 1
    def fields(widths):
        target = make_plan(CNF(1, tuple((1,)*width for width in widths))).target
        return [target.target, max(target.items), target.target_bits, target.item_bits]

    orderings['strict_controls'] = [
        dict(widths=[[10,6],[6,10]],fields=[fields((10,6)),fields((6,10))]),
        dict(widths=[[3,5,12],[3,12,5]],fields=[fields((3,5,12)),fields((3,12,5))]),
    ]
    assert [c['fields'] for c in orderings['strict_controls']] == [
        [[588,530,10,10],[596,510,10,9]],
        [[4064,3678,12,12],[4232,3615,13,12]],
    ]
    pinned = ['np/research/mixed_radix/mixed_radix.py','np/research/mixed_radix/compare.py',
              'np/research/mixed_radix/README.md','np/formal/check_sat_subset_sum.py',
              'np/transforms/numeric.py','np/encodings/partition_forward.py',
              'np/families/numeric.py','np/model.py']
    result = dict(successful=True, canonical_admission=False, production_admission=False,
                  scope='Fixed per-clause binary slack and carry-free positional layout. Python prototype and conditional dominance comparisons; universal Lean obligations remain open.',
                  stats=stats, orderings=orderings, memory=memory, peak_job_commit_bytes=peak_memory(),
                  elapsed_seconds=time.monotonic()-start,
                  sha256={p: hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in pinned})
    Path(__file__).with_name('verification.json').write_text(json.dumps(result, indent=2)+'\n',encoding='utf-8')
    print(stats, orderings, memory, 'peak', result['peak_job_commit_bytes'])


if __name__ == '__main__':
    main()
