"""Independent checks for the isolated Partition field frontier and its codecs."""

from collections import Counter
import hashlib
from itertools import combinations_with_replacement, permutations, product
import json
from math import comb
from pathlib import Path
from random import Random
import sys
import time

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))

from np.optimality.memory import limit_memory, peak_memory
from np.research.partition_tags.payload_certificate import dynamic_raw, worlds


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def unrank(n, k, index):
    if not 0 <= index < choose(n, k):
        raise ValueError('rank outside the fixed-cardinality class')
    word = []
    for remaining in range(n-1, -1, -1):
        zeros = choose(remaining, k)
        selected = index >= zeros
        word.append(selected)
        if selected:
            index -= zeros
            k -= 1
    return tuple(word)


def rank(n, k, word):
    if len(word) != n or any(type(bit) is not bool for bit in word) or sum(word) != k:
        raise ValueError('invalid fixed-cardinality word')
    index = 0
    for remaining, selected in zip(range(n-1, -1, -1), word):
        if selected:
            index += choose(remaining, k)
            k -= 1
    return index


def encode_unit(n, normalized, source, tag):
    if not 0 <= source < 8 or not 0 <= tag:
        raise ValueError('invalid source or tag')
    word = unrank(n-int(normalized), n//2, source+8*tag)
    return (False,)+word if normalized else word


def decode_unit(n, normalized, word):
    if normalized and (not word or word[0] is not False):
        raise ValueError('invalid normalized pivot')
    index = rank(n-int(normalized), n//2, word[1:] if normalized else word)
    tag, source = divmod(index, 8)
    return source, tag


def check_circle():
    arcs = [frozenset((start+i)%7 for i in range(3)) for start in range(7)]
    for selected in product((False, True), repeat=7):
        chosen = [a for a, include in zip(arcs, selected) if include]
        if all(a & b for a in chosen for b in chosen):
            assert len(chosen) <= 3
    incidence = Counter()
    for order in permutations(range(7)):
        for arc in arcs:
            incidence[frozenset(order[i] for i in arc)] += 1
    assert len(incidence) == 35 and set(incidence.values()) == {1008}
    return dict(start_subsets=128, permutations=5040, triples=35, incidence_per_triple=1008)


def check_weight_bounds():
    sizes = {}
    for n in (6, 7):
        profiles = 0
        maximum = 0
        for items in combinations_with_replacement(range(1, 9), n):
            accepted = worlds(items)
            raw = len(accepted)
            assert raw == dynamic_raw(items)
            assert (raw <= 14 or raw == 20) if n == 6 else (raw <= 30)
            maximum = max(maximum, raw)
            profiles += 1
        sizes[str(n)] = dict(profiles=profiles, target_worlds=profiles*2**n, largest_raw_count=maximum)
    return sizes


def check_unit_counts():
    row = [1]
    counts = []
    for n in range(31):
        raw = row[n//2] if n%2 == 0 else 0
        normalized = 1 if n == 0 else raw//2
        assert raw == (choose(n, n//2) if n%2 == 0 else 0)
        if n and n%2 == 0:
            assert normalized == choose(n-1, n//2)
        counts.append(dict(n=n,raw=raw,normalized=normalized))
        row = [a+b for a,b in zip([0]+row,row+[0])]
    for field, expected in [('raw',14),('normalized',30)]:
        assert all(r[field] != 8 for r in counts)
        assert next(r['n'] for r in counts if r[field]>=16 and r[field]%8==0) == expected
    return counts


def check_codecs():
    small = 0
    for n in range(13):
        visited = Counter()
        for word in product((False,True), repeat=n):
            k = sum(word)
            index = rank(n,k,word)
            assert index == visited[k]
            assert unrank(n,k,index) == word
            visited[k] += 1
            small += 1
        assert all(visited[k] == choose(n,k) for k in range(n+1))

    raw = 3432
    assert raw == choose(14,7)
    raw_images = set()
    for index in range(raw):
        tag, source = divmod(index,8)
        word = encode_unit(14,False,source,tag)
        assert sum(word) == 7 and decode_unit(14,False,word) == (source,tag)
        raw_images.add(word)
    assert raw_images == set(worlds((1,)*14))

    normalized = 77558760
    assert normalized == choose(29,15)
    rng = Random(30)
    tags = {0,1,normalized//8-2,normalized//8-1}
    tags.update(rng.randrange(normalized//8) for _ in range(256))
    for tag, source in product(tags,range(8)):
        word = encode_unit(30,True,source,tag)
        assert len(word)==30 and word[0] is False and sum(word)==15
        assert decode_unit(30,True,word) == (source,tag)
        assert encode_unit(30,True,*decode_unit(30,True,word)) == word
    return dict(small_words=small, raw_witnesses=raw, raw_worlds=2**14, raw_factor=raw//8,
                normalized_witnesses=normalized, normalized_factor=normalized//8,
                normalized_sampled_inverse_pairs=8*len(tags))


def main():
    started = time.monotonic()
    memory = limit_memory(150)
    results = dict(circle=check_circle(), bounded_weights=check_weight_bounds(),
                   unit_counts=check_unit_counts(), codecs=check_codecs())
    inputs = [Path(__file__).resolve(),Path(__file__).with_name('FIELD_FRONTIER.md'),
              Path(__file__).with_name('payload_certificate.py')]
    report = dict(successful=True,lean_admission=False,canonical_admission=False,
                  scope='Written arbitrary-weight coordinate frontier with independent finite premises and codec replay. Unit counts are exact; large normalized rank/unrank is sampled in Python.',
                  **results, memory=memory, peak_job_commit_bytes=peak_memory(),
                  elapsed_seconds=time.monotonic()-started,
                  sha256={p.relative_to(ROOT).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in inputs})
    Path(__file__).with_suffix('.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    print(results['bounded_weights'],results['codecs'],'peak',report['peak_job_commit_bytes'])


if __name__ == '__main__':
    main()
