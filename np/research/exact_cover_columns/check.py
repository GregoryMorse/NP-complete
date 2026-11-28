"""Check both clause layouts and compare the registered ILP with its reference."""

from itertools import product

from np.classic import BinaryILP, ExactCover, normalized_clauses
from np.optimality.memory import limit_memory, peak_memory
from np.registry import build_reduction
from np.research.local_clause_graphs.check_prefix_rows import cases


def assignments(n):
    return product((False, True), repeat=n)


def clause_layout(source, single):
    clauses = normalized_clauses(source)
    if () in clauses:
        return ExactCover(1, ()), ()
    blocks = source.nvars + len(clauses)
    rows = [[i] for i in range(source.nvars) for _ in range(2)]
    locals_by_clause = []
    start = blocks
    for j, clause in enumerate(clauses):
        variables = tuple(abs(literal) - 1 for literal in clause)
        signs = tuple(literal > 0 for literal in clause)
        width = len(clause)
        first = len(rows)
        allowed = tuple(w for w in assignments(width) if w != tuple(not s for s in signs))
        for i, (v, sign) in enumerate(zip(variables, signs)):
            if single:
                rows[2 * v + int(sign)].append(start + i)
            else:
                for bit in (False, True):
                    rows[2 * v + int(bit)].append(start + 2 * i + int(bit))
        for word in allowed:
            ports = (start + i for i in range(width) if word[i] != signs[i]) if single else (
                start + 2 * i + int(not word[i]) for i in range(width))
            rows.append([source.nvars + j, *ports])
        locals_by_clause.append((variables, first, allowed))
        start += width if single else 2 * width
    return ExactCover(start, tuple(rows)), tuple(locals_by_clause)


def mask_for(source_word, target, locals_by_clause):
    rows = {2 * i + int(b) for i, b in enumerate(source_word)}
    for variables, start, allowed in locals_by_clause:
        rows.add(start + allowed.index(tuple(source_word[v] for v in variables)))
    return tuple(i in rows for i in range(len(target.sets)))


def covers(p):
    """Scan every feasible prefix of the row bits, pruning overlap and missing elements."""
    masks = tuple(sum(1 << e for e in row) for row in p.sets)
    full = (1 << p.universe) - 1
    suffix = [0] * (len(masks) + 1)
    for i in reversed(range(len(masks))):
        suffix[i] = suffix[i + 1] | masks[i]

    def visit(i, seen, w):
        if seen | suffix[i] != full:
            return
        if i == len(masks):
            yield w
            return
        yield from visit(i + 1, seen, (*w, False))
        if not (seen & masks[i]):
            yield from visit(i + 1, seen | masks[i], (*w, True))

    return visit(0, 0, ())


def check_clause_layouts():
    profiles = source_worlds = witnesses = smaller = oracle_profiles = 0
    for source in cases():
        profiles += 1
        source_worlds += 1 << source.nvars
        accepted = {w for w in assignments(source.nvars) if source.accepts(w)}
        reduced = build_reduction("X01", source)
        original, original_blocks = clause_layout(source, False)
        smaller_layout, compact_blocks = clause_layout(source, True)
        assert reduced.target == original
        assert original_blocks == compact_blocks
        original_words = set(covers(original))
        compact_words = set(covers(smaller_layout))
        expected = {mask_for(w, original, original_blocks) for w in accepted}
        assert original_words == compact_words == expected
        witnesses += len(original_words)
        if len(original.sets) <= 11:
            oracle_profiles += 1
            for target in (original, smaller_layout):
                assert {w for w in assignments(len(target.sets)) if target.accepts(w)} == expected
        for word in accepted:
            image = mask_for(word, original, original_blocks)
            assert reduced.encode(word) == image
            assert reduced.decode(image) == word
        widths = tuple(map(len, normalized_clauses(source)))
        if 0 in widths:
            assert original == smaller_layout == ExactCover(1, ())
        else:
            n = source.nvars
            block_count = n + len(widths)
            rows = 2 * n + sum((1 << d) - 1 for d in widths)
            assert original.size.sets == smaller_layout.size.sets == rows
            assert original.universe == block_count + 2 * sum(widths)
            assert smaller_layout.universe == block_count + sum(widths)
            assert original.size.incidences == rows + sum(d * ((1 << d) + 1) for d in widths)
            assert smaller_layout.size.incidences == rows + sum(d * (1 << (d - 1)) for d in widths)
            if widths:
                smaller += 1
                assert smaller_layout.size.incidences < original.size.incidences
    return dict(profiles=profiles, source_worlds=source_worlds, accepted_per_layout=witnesses,
                strict_savings=smaller, full_bit_oracle_profiles_per_layout=oracle_profiles)


def private_ilp(cover):
    columns = tuple(tuple(int(e in row) for row in cover.sets) for e in range(cover.universe))
    counts = tuple(map(sum, columns))
    if 0 in counts:
        return BinaryILP(0, ((),), (-1,), 1, 1)
    rows = []
    rhs = []
    for column, frequency in zip(columns, counts):
        if frequency > 1:
            rows.append(column)
            rhs.append(1)
        rows.append(tuple(-c for c in column))
        rhs.append(-1)
    width = 1 + any(c > 1 for c in counts)
    return BinaryILP(len(cover.sets), tuple(rows), tuple(rhs), width, width)


def paired_ilp(cover):
    """The original signed pair for every declared element, for small inputs."""
    rows = tuple(tuple(int(e in row) for row in cover.sets) for e in range(cover.universe))
    matrix = tuple(signed for row in rows for signed in (row, tuple(-c for c in row)))
    return BinaryILP(len(cover.sets), matrix, (1, -1) * cover.universe,
                     1 + bool(cover.size.incidences), 1 + bool(cover.universe))


def incidence_cases():
    for u, t in product(range(4), range(5)):
        for data in assignments(u * t):
            yield ExactCover(u, tuple(tuple(e for e in range(u) if data[j * u + e]) for j in range(t)))


def check_ilp():
    profiles = worlds = witnesses = compact_worlds = smaller = 0
    for cover in incidence_cases():
        u, t = cover.universe, len(cover.sets)
        incidences = cover.size.incidences
        reduced = build_reduction("X03", cover)
        target = paired_ilp(cover)
        assert target.nvars == t
        rows = tuple(tuple(int(e in row) for row in cover.sets) for e in range(u))
        assert target.matrix == tuple(signed for row in rows for signed in (row, tuple(-c for c in row)))
        assert target.rhs == (1, -1) * u
        assert target.size.nonzeros == 2 * incidences
        assert target.coefficient_bits == 1 + bool(incidences)
        assert target.rhs_bits == 1 + bool(u)
        assert target.parameters["integer_payload_bits"] == 2 * u * (t * target.coefficient_bits + target.rhs_bits)
        compact = private_ilp(cover)
        assert reduced.target == compact
        frequencies = tuple(map(sum, rows))
        missing = 0 in frequencies
        if missing:
            assert compact.nvars == 0 and not compact.accepts(())
            compact_worlds += 1
        else:
            compact_worlds += 1 << t
            assert compact.nvars == t
            assert len(compact.matrix) == u + sum(s > 1 for s in frequencies)
            assert compact.size.nonzeros == sum(s * (1 + (s > 1)) for s in frequencies)
        old_parameters = target.parameters
        new_parameters = compact.parameters
        for key in ("n", "m", "nnz", "b_A", "b_rhs", "integer_payload_bits"):
            assert new_parameters[key] <= old_parameters[key]
        smaller += new_parameters["m"] < old_parameters["m"]
        profiles += 1
        for w in assignments(t):
            worlds += 1
            assert cover.accepts(w) == target.accepts(w)
            assert cover.accepts(w) == (not missing and compact.accepts(w))
            if cover.accepts(w):
                witnesses += 1
                assert reduced.encode(w) == reduced.decode(w) == w
    return dict(profiles=profiles, reference_target_worlds=worlds, accepted_pairs=witnesses,
                registered_target_worlds=compact_worlds, strict_row_savings=smaller)


def check_local_minima():
    checked = profiles = 0
    for d in range(1, 4):
        for signs in assignments(d):
            allowed = tuple(w for w in assignments(d) if any(a == b for a, b in zip(w, signs)))
            for i, sign in enumerate(signs):
                profiles += 1
                admissible = []
                for column in assignments(2 + len(allowed)):
                    checked += 1
                    first = column[:2]
                    last = column[2:]
                    if all(first[int(w[i])] != bit for w, bit in zip(allowed, last)):
                        if any(first[int(not w[i])] == bit for w, bit in zip(allowed, last)):
                            assert all(first[int(not w[i])] == bit for w, bit in zip(allowed, last))
                            admissible.append(sum(column))
                port = (not sign, sign, *(w[i] != sign for w in allowed))
                assert min(admissible) == sum(port) == (1 << (d - 1))
    return dict(profiles=profiles, columns=checked)


def main():
    limit_memory(90)
    print("Clause layouts", check_clause_layouts(), flush=True)
    print("Local column minima", check_local_minima(), flush=True)
    print("ILP layout", check_ilp(), flush=True)
    print("Peak bytes", peak_memory())


if __name__ == "__main__":
    main()
