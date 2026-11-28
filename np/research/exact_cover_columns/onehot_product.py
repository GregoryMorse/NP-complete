"""Retain the row bits and select their unique active position by two axes."""

from dataclasses import dataclass
from math import isqrt

from np.circuits import CircuitCNF
from np.encodings.cover_incidence import indexed_columns
from np.encodings.exact_one import emit
from np.model import CNF


@dataclass(frozen=True, order=True)
class Cost:
    helpers: int
    clauses: int
    literals: int

    def dominates(self, other):
        return self != other and (self.helpers <= other.helpers and self.clauses <= other.clauses
                                  and self.literals <= other.literals)


def sequential_cost(d):
    if d <= 3:
        return Cost(0, 1 + d * (d - 1) // 2, d * d)
    return Cost(d - 3, 4 * d - 8, 9 * d - 18)


def product_cost(d, nrows, ncols):
    rows, cols = sequential_cost(nrows), sequential_cost(ncols)
    padding = nrows * ncols - d
    return Cost(nrows + ncols + rows.helpers + cols.helpers, 3 * d + padding + rows.clauses + cols.clauses,
                7 * d + 2 * padding + rows.literals + cols.literals)


def choices(d):
    """Componentwise frontier within the prefix and two-axis layouts."""
    sizes = {sequential_cost(d): [None]}
    for nrows in range(2, isqrt(d) + 2):
        ncols = (d + nrows - 1) // nrows
        if nrows <= ncols:
            sizes.setdefault(product_cost(d, nrows, ncols), []).append((nrows, ncols))
    return {size: tuple(shapes) for size, shapes in sizes.items()
            if not any(other.dominates(size) for other in sizes)}


@dataclass(frozen=True)
class Block:
    arity: int
    dimensions: tuple[int, int] | None
    circuit: CircuitCNF
    cnf: CNF

    def extend(self, values):
        if self.dimensions is None:
            return self.circuit.evaluate(values)
        nrows, ncols = self.dimensions
        active = values.index(True)
        row, col = divmod(active, ncols)
        selectors = tuple(i == row for i in range(nrows)) + tuple(i == col for i in range(ncols))
        return self.circuit.evaluate((*values, *selectors))


def block(d, shape=None):
    if shape is None:
        circuit = CircuitCNF(d, width_three=True, constant=False)
        emit(circuit, range(1, d + 1), compact=True)
        return Block(d, None, circuit, circuit.finish())

    nrows, ncols = shape
    if min(nrows, ncols) <= 0 or d > nrows * ncols:
        raise ValueError("the rectangular layout must contain all active positions")
    circuit = CircuitCNF(d + nrows + ncols, width_three=True, constant=False)
    rows = tuple(range(d + 1, d + nrows + 1))
    cols = tuple(range(d + nrows + 1, d + nrows + ncols + 1))
    emit(circuit, rows, compact=True)
    emit(circuit, cols, compact=True)
    for slot in range(nrows * ncols):
        i, j = divmod(slot, ncols)
        row, col = rows[i], cols[j]
        if slot < d:
            x = slot + 1
            circuit.clause((-x, row))
            circuit.clause((-x, col))
            circuit.clause((-row, -col, x))
        else:
            circuit.clause((-row, -col))
    return Block(d, shape, circuit, circuit.finish())


@dataclass(frozen=True)
class CoverEncoding:
    source_bits: int
    columns: tuple
    target: CNF

    def encode(self, word):
        tail = []
        for indices, local in self.columns:
            ext = local.extend(tuple(word[i - 1] for i in indices))
            tail.extend(ext[local.arity:])
        return (*word, *tail)

    def decode(self, word):
        return word[:self.source_bits]


def cover_to_cnf(cover):
    """Choose the fewest helpers per column, with clauses and literals as tie-breakers."""
    n = len(cover.sets)
    columns = indexed_columns(cover.sets)
    if len(columns) != cover.universe:
        return CoverEncoding(n, (), CNF(0, ((),)))
    next_id = n + 1
    profile = []
    clauses = []
    for i in range(cover.universe):
        indices = tuple(j + 1 for j in columns[i])
        frontier = choices(len(indices))
        local = block(len(indices), frontier[min(frontier)][0])
        helpers = local.cnf.nvars - len(indices)
        labels = indices + tuple(range(next_id, next_id + helpers))
        for clause in local.cnf.clauses:
            clauses.append(tuple(labels[abs(literal) - 1] * (1 if literal > 0 else -1) for literal in clause))
        profile.append((indices, local))
        next_id += helpers
    return CoverEncoding(n, tuple(profile), CNF(next_id - 1, tuple(clauses)))
