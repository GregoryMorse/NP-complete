"""Direct clause-local grid substitution for arbitrary declared CNFs."""
from dataclasses import dataclass

from np.model import CNF, CNFSize
from np.research.retained_or.grid import Gadget, build


@dataclass(frozen=True)
class Block:
    clause: tuple[int, ...]
    gadget: Gadget

    def values(self, assignment):
        return tuple(assignment[abs(literal) - 1] == (literal > 0)
                     for literal in self.clause)


@dataclass(frozen=True)
class GridReduction:
    source: CNF
    target: CNF
    blocks: tuple[Block, ...]
    mode: str
    predicted_size: CNFSize

    def decode(self, target_word):
        if not self.target.accepts(target_word):
            raise ValueError("expected a satisfying grid assignment")
        original = tuple(target_word[:self.source.nvars])
        if not self.source.accepts(original):
            raise AssertionError("grid projection was not a source witness")
        return original

    def lift(self, source_word, ports=None, *, tag=False):
        if not self.source.accepts(source_word):
            raise ValueError("expected a satisfying source assignment")
        if tag and self.mode != "strict":
            raise ValueError("the instance has no division tag")
        if ports is not None and (self.mode != "decision" or len(ports) != len(self.blocks)):
            raise ValueError("explicit port choices require the decision variant")
        result = list(source_word)
        for index, block in enumerate(self.blocks):
            values = block.values(source_word)
            selected = values.index(True) if ports is None else ports[index]
            extension = block.gadget.extend(values, selected)
            result.extend(extension[len(values):])
        if self.mode == "strict":
            result.append(tag)
        return tuple(result)


def grid_reduce(source, mode):
    if mode not in ("decision", "exact", "strict"):
        raise ValueError("unknown contract")
    gadget_mode = "decision" if mode == "decision" else "exact"
    output = []
    blocks = []
    next_variable = source.nvars + 1
    clauses = occurrences = 0
    for row in source.clauses:
        width = len(row)
        if width <= 3:
            output.append(row)
            clauses += 1
            occurrences += width
            continue
        gadget = build(width, gadget_mode)
        blocks.append(Block(row, gadget))
        extra = gadget.cnf.nvars - width
        names = row + tuple(range(next_variable, next_variable + extra))
        output.extend(tuple(names[abs(lit) - 1] * (1 if lit > 0 else -1) for lit in clause)
                      for clause in gadget.cnf.clauses)
        r, s = (len(layout.choices) for layout in gadget.axes)
        clauses += r * s + 4 * (r + s) - 12
        occurrences += 2 * r * s + width + 9 * (r + s) - 28
        if gadget_mode == "exact":
            early_rows = min(width, (r - 1) * s)
            early_cols = width - width // s
            clauses += early_rows + early_cols
            occurrences += 2 * early_rows + 3 * early_cols
        next_variable += 2 * (r + s) - 4
    variables = next_variable - 1 + (mode == "strict")
    return GridReduction(source, CNF(variables, tuple(output)), tuple(blocks), mode,
                         CNFSize(variables, clauses, occurrences))
