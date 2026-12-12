"""Use the last literal directly in the terminal NAE constraint."""

from dataclasses import replace

from np.families.boolean import TripleFormula
from np.families.boolean_gadgets import nae_or
from np.reductions import count_factor
from np.transforms.boolean import sat_to_nae


def compact_sat_to_nae(source, *, source_id="sat", normalized=True):
    baseline = sat_to_nae(source, source_id=source_id, normalized=normalized)
    if any(not c for c in source.clauses):
        return baseline
    gates, triples = [], []
    next_var = source.nvars + 2
    for row in source.clauses:
        literals = tuple(lit + (1 if lit > 0 else -1) for lit in row)
        first = literals[0]
        for lit in literals[1:-1]:
            triples.extend(nae_or(first, lit, next_var, 1))
            gates.append((first, lit))
            first = next_var
            next_var += 1
        triples.append((first, literals[-1] if len(literals) >= 2 else 1, 1))
    target = TripleFormula(next_var - 1, tuple(triples), baseline.target.kind)

    def encode(word):
        if not source.accepts(word):
            raise ValueError("invalid source assignment")
        values = [False, *word]
        for a, b in gates:
            values.append(values[abs(a) - 1] == (a > 0) or values[abs(b) - 1] == (b > 0))
        return tuple(values)

    def decode(word):
        if not target.accepts(word):
            raise ValueError("invalid NAE assignment")
        return tuple(word[i + 1] != word[0] for i in range(source.nvars))

    return replace(baseline, id="compact_sat_to_nae", target=target, predicted_size=target.size,
                   encode=encode, decode=decode, metadata={'count_factor': count_factor(baseline)})


def tag_raw_nae(built):
    """Expose the reference phase of a reduction ending in raw NAE."""
    if built.target_id != 'nae-3sat' or count_factor(built) != 2:
        raise ValueError("expected a raw NAE reduction with factor two")

    def encode_tagged(word, tag):
        canonical = built.encode(word)
        return tuple(not bit for bit in canonical) if tag else canonical

    def decode_tagged(word):
        return built.decode(word), int(word[0])

    return replace(built, encode_tagged=encode_tagged, decode_tagged=decode_tagged)
