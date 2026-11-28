"""Reconcile the Lean payload proofs with independent Python witness checks."""

import json

from np.formal.check_numeric_ilp import strict_equal
from np.research.partition_tags import payload_certificate as oracle
from np.testing.zero_blocks import encode_partition_three, encode_three


def bits(mask, width):
    return tuple(bool(mask & (1 << i)) for i in range(width))


def mask(word):
    return sum(1 << i for i, bit in enumerate(word) if bit)


def expected_codec(name, items, normalized, encode):
    inverse = {v: u for u, v in enumerate(encode)}
    valid = {mask(w) for w in oracle.worlds(items) if not normalized or not w[0]}
    assert len(encode) == len(inverse) and set(inverse) == valid
    target = [[v, inverse[v], v] if v in valid else [v] for v in range(2**len(items))]
    item_bits = max(items).bit_length()
    return dict(name=name, items=list(items), item_bits=item_bits, payload=len(items)*item_bits,
                source=[[u, v, u] for u, v in enumerate(encode)], target=target)


def check(text, certificate_path):
    data = json.loads(text)
    evidence = json.loads(certificate_path.read_text(encoding='utf-8'))
    spectra = []
    for n, key in ((6, 'two_bit_six'), (7, 'two_bit_seven')):
        counts = {tuple(row['items']): row for row in evidence['certificate'][key]}
        for ones in range(n+1):
            for twos in range(n-ones+1):
                items = (1,)*ones + (2,)*twos + (3,)*(n-ones-twos)
                row = counts[items]
                spectra.append([n, ones, twos, row['raw'], row['normalized']])
    units = [[row['n'], row['raw'], row['normalized']] for row in evidence['certificate']['unit']]
    source = [bits(u, 3) for u in range(8)]
    normalized = [mask(encode_partition_three(w)) for w in source]
    strict_items = (1, 1, 2, 2, 3, 3, 3, 3)
    strict = sorted(mask(w) for w in oracle.worlds(strict_items) if not w[0])
    codecs = [
        expected_codec('raw_exact', (1, 1, 1, 1, 2), False, [mask(encode_three(w)) for w in source]),
        expected_codec('normalized_exact', (1, 1, 2, 2, 2, 3, 3), True, normalized),
        expected_codec('raw_strict', (1, 1, 2, 2, 2, 3, 3), False, normalized + [127 ^ v for v in normalized]),
        expected_codec('normalized_strict', strict_items, True, strict),
    ]
    strict_equal(data, dict(spectrum=spectra, unit=units, decision=[True, True], codecs=codecs))
    assert [len(c['source']) for c in codecs] == [8, 8, 16, 16]
    return dict(spectrum_profiles=len(spectra), unit_profiles=len(units),
                source_witness_tags=sum(len(c['source']) for c in codecs),
                target_worlds=sum(len(c['target']) for c in codecs),
                inverse_pairs_each_direction=sum(len(c['source']) for c in codecs),
                decision_conventions=2)
