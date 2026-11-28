"""Assignment-preserving clause normalization for arbitrary CNF widths."""


def normalized_clauses(p):
    return tuple(
        sorted(
            {
                tuple(sorted(row))
                for row in map(set, p.clauses)
                if not any(-x in row for x in row)
            }
        )
    )
