"""Recognize functional table rows in a tight cover, using only its graph."""

from dataclasses import dataclass
from itertools import product
from .independent_sets import indices


@dataclass(frozen=True)
class TableView:
    view: object
    pairs: tuple
    tables: tuple
    clauses: tuple

    def encode(self, deletion):
        return tuple(not deletion[self.view.original[b]] for a, b in self.pairs)

    def decode(self, values):
        kept = {pair[int(value)] for pair, value in zip(self.pairs, values)}
        for scope, rows in self.tables:
            pattern = tuple(bool(values[i]) for i in scope)
            kept.add(rows[pattern])
        result = [False] * self.view.slots
        for i, slot in enumerate(self.view.original):
            result[slot] = i not in kept
        return tuple(result)


def recognize(view, partition):
    """A checked one-row-per-input-pattern relation, with scopes at most three.

    Caller must prove that the deletion bound equals N minus the number of
    clique classes. No optional deletion slot then has budget to be true.
    """
    blocks = tuple(tuple(indices(group)) for group in partition)
    pairs = tuple(block for block in blocks if len(block) == 2)
    owner = {v: (i, bit) for i, pair in enumerate(pairs) for bit, v in enumerate(pair)}
    adj = view.conflicts
    pair_mask = sum(1 << v for v in owner)
    # Different Boolean pairs must be independent of one another.
    for pair in pairs:
        mask = sum(1 << v for v in pair)
        if any(adj[v] & pair_mask & ~mask for v in pair):
            return None
    tables, clauses = [], []
    for block in blocks:
        if len(block) == 2:
            continue
        mask = sum(1 << v for v in block)
        scope, rows = None, {}
        for v in block:
            if adj[v] & ~(mask | pair_mask):
                return None
            choices = {}
            for neighbor in indices(adj[v] & pair_mask):
                i, bit = owner[neighbor]
                if i in choices:
                    return None
                choices[i] = not bit  # Keep the opposite, nonadjacent pair vertex.
            row_scope = tuple(sorted(choices))
            if len(row_scope) > 3 or (scope is not None and row_scope != scope):
                return None
            scope = row_scope
            pattern = tuple(choices[i] for i in scope)
            if pattern in rows:
                return None
            rows[pattern] = v
        for pattern in product((False, True), repeat=len(scope)):
            if pattern not in rows:
                clauses.append(
                    tuple(-(i + 1) if bit else i + 1 for i, bit in zip(scope, pattern))
                )
        tables.append((scope, rows))
    return TableView(view, pairs, tuple(tables), tuple(clauses))
