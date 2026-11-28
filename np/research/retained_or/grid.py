"""Width-three OR gadgets whose projected ports retain their original labels."""
from dataclasses import dataclass
from itertools import product
from math import prod

from np.model import CNF


@dataclass(frozen=True)
class Axis:
    choices: tuple[int, ...]
    prefixes: tuple[int, ...]
    clauses: tuple[tuple[int, ...], ...]
    next_variable: int

    def assignment(self, selected):
        return (tuple(i == selected for i in range(len(self.choices))) +
                tuple(selected <= i for i in range(1, len(self.prefixes))))


def axis(first, width):
    choices = tuple(range(first, first + width))
    prefixes = choices[:1] + tuple(range(first + width, first + 2 * width - 2))
    clauses = []
    for i in range(1, width - 1):
        previous, value, current = prefixes[i - 1], choices[i], prefixes[i]
        clauses.extend(((previous, value, -current), (-previous, current), (-value, current)))
    clauses.extend((-previous, -value) for previous, value in zip(prefixes, choices[1:]))
    clauses.append((prefixes[-1], choices[-1]))
    return Axis(choices, prefixes, tuple(clauses), first + 2 * width - 2)


@dataclass(frozen=True)
class Gadget:
    arity: int
    axes: tuple[Axis, ...]
    mode: str
    cnf: CNF

    def extend(self, boundary, port, *, tag=False):
        if not 0 <= port < self.arity or len(boundary) != self.arity or not boundary[port]:
            raise ValueError("the selected port must be true")
        if self.mode != "decision" and any(boundary[:port]):
            raise ValueError("the counted variants select the first true port")
        if tag and self.mode != "strict":
            raise ValueError("the instance has no division tag")
        coordinates = []
        for axis_layout in reversed(self.axes):
            port, choice = divmod(port, len(axis_layout.choices))
            coordinates.append(choice)
        values = tuple(boundary) + tuple(
            value for axis_layout, choice in zip(self.axes, reversed(coordinates))
            for value in axis_layout.assignment(choice))
        return values + (tag,) if self.mode == "strict" else values


def dimensions(arity, target_width):
    count = min(target_width - 1, (arity - 1).bit_length())
    low, high = 2, arity
    while low < high:
        middle = (low + high) // 2
        if middle**count >= arity:
            high = middle
        else:
            low = middle + 1
    lengths = [low] * count
    capacity = prod(lengths)
    if low > 2:
        for i in range(count - 1, -1, -1):
            smaller = capacity // low * (low - 1)
            if smaller < arity:
                break
            lengths[i] = low - 1
            capacity = smaller
    return tuple(lengths)


def build(arity, mode, *, target_width=3):
    if arity < 3 or target_width < 3 or mode not in ("decision", "exact", "strict"):
        raise ValueError("expected arity and target width at least three and a supported contract")
    lengths = dimensions(arity, target_width)
    axes = []
    next_variable = arity + 1
    for length in lengths:
        layout = axis(next_variable, length)
        axes.append(layout)
        next_variable = layout.next_variable
    rows = [row for layout in axes for row in layout.clauses]
    for port, coordinates in enumerate(product(*(range(length) for length in lengths)), 1):
        guards = tuple(-layout.choices[i] for layout, i in zip(axes, coordinates))
        if port > arity:
            rows.append(guards)
            continue
        rows.append(guards + (port,))
        if mode != "decision":
            for j, (layout, i) in enumerate(zip(axes, coordinates)):
                if i < lengths[j] - 1:
                    rows.append(guards[:j] + (-port, layout.prefixes[i]))
    n = next_variable - 1 + (mode == "strict")
    return Gadget(arity, tuple(axes), mode, CNF(n, tuple(rows)))
