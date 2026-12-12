"""Use phase aliases to shorten the registered positive NAE pair gadgets."""

from dataclasses import replace

from np.families.boolean import TripleFormula
from np.transforms.boolean import nae_positive, nae_positive_shape


def compact_positive_nae(source):
    baseline = nae_positive(source)
    clean, bad, negative_labels, binaries = nae_positive_shape(source)
    if bad or not (negative_labels or binaries):
        return baseline

    complement = {x: source.nvars + i for i, x in enumerate(negative_labels, 1)}
    same = source.nvars + len(negative_labels) + 1
    opposite = same + 1
    aliases = {1: same}
    if 1 in complement:
        aliases[complement[1]] = opposite

    def assertion(a, b, allowed):
        chosen = allowed.get(a) or allowed.get(b)
        if chosen is not None:
            return ((a, b, chosen),)
        return ((a, b, same), (a, b, opposite))

    tape = list(baseline.target.clauses[:9])
    for label, slot in complement.items():
        tape.extend(assertion(label, slot, {1: same}))
    for row in clean:
        translated = tuple(x if x > 0 else complement[-x] for x in row)
        support = sorted(set(translated))
        if len(support) == 2:
            tape.extend(assertion(*support, aliases))
        else:
            tape.append(translated)
    target = TripleFormula(baseline.target.nvars, tuple(tape), baseline.target.kind)
    return replace(baseline, id="compact_positive_nae", target=target, predicted_size=target.size,
                   metadata={'count_factor': 1})


def eliminated_pair_rows(source):
    """Closed savings against B06 in terms of the cleaned source rows."""
    clean, bad, negative_labels, _ = nae_positive_shape(source)
    if bad:
        return 0
    return int(1 in negative_labels) + sum(
        len(set(row)) == 2 and any(abs(x) == 1 for x in row) for row in clean
    )
