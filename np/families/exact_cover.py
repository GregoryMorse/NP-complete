"""Algorithm X on indexed rows, forced columns, and memoized residual counts."""

from itertools import product


class Engine:
    def __init__(self, p):
        self.rows = tuple(p.sets)
        columns = {}
        for j, row in enumerate(self.rows):
            for element in row:
                columns[element] = columns.get(element, 0) | (1 << j)
        self.impossible = len(columns) != p.universe
        self.empty = tuple(j for j, row in enumerate(self.rows) if not row)
        if self.impossible:
            return
        self.columns = tuple(columns[i] for i in range(p.universe))
        self.masks = tuple(sum(1 << i for i in row) for row in self.rows)
        self.conflicts = tuple(self._row_conflict(row) for row in self.rows)
        self.initial = (
            (1 << p.universe) - 1,
            sum(1 << j for j, row in enumerate(self.rows) if row),
        )

    def _row_conflict(self, row):
        result = 0
        for i in row:
            result |= self.columns[i]
        return result

    def advance(self, uncovered, available):
        forced = 0
        while uncovered:
            remaining, options = uncovered, None
            while remaining:
                bit = remaining & -remaining
                remaining ^= bit
                choices = self.columns[bit.bit_length() - 1] & available
                if options is None or choices.bit_count() < options.bit_count():
                    options = choices
                if not choices:
                    return uncovered, available, forced, 0
                if choices & (choices - 1) == 0:
                    break
            if options & (options - 1):
                return uncovered, available, forced, options
            j = options.bit_length() - 1
            forced |= options
            uncovered &= ~self.masks[j]
            available &= ~self.conflicts[j]
        return uncovered, available, forced, None

    def models(self):
        if self.impossible:
            return
        stack = [(*self.initial, 0)]
        while stack:
            uncovered, available, chosen = stack.pop()
            uncovered, available, forced, options = self.advance(uncovered, available)
            chosen |= forced
            if options is None:
                for bits in product((False, True), repeat=len(self.empty)):
                    selection = chosen | sum(
                        1 << j for j, b in zip(self.empty, bits) if b
                    )
                    yield tuple(
                        bool(selection & (1 << j)) for j in range(len(self.rows))
                    )
            elif options:
                children = []
                while options:
                    bit = options & -options
                    options ^= bit
                    j = bit.bit_length() - 1
                    children.append(
                        (
                            uncovered & ~self.masks[j],
                            available & ~self.conflicts[j],
                            chosen | bit,
                        )
                    )
                stack.extend(reversed(children))

    def count(self):
        if self.impossible:
            return 0
        cache, actions = {}, {}
        stack = [self.initial]
        while stack:
            state = stack[-1]
            if state in cache:
                stack.pop()
                continue
            if state not in actions:
                uncovered, available, _, options = self.advance(*state)
                if options is None or options == 0:
                    cache[state] = int(options is None)
                    continue
                children = []
                while options:
                    bit = options & -options
                    options ^= bit
                    j = bit.bit_length() - 1
                    children.append(
                        (uncovered & ~self.masks[j], available & ~self.conflicts[j])
                    )
                actions[state] = tuple(children)
            missing = tuple(d for d in actions[state] if d not in cache)
            if missing:
                stack.extend(missing)
            else:
                cache[state] = sum(cache[d] for d in actions[state])
        return (1 << len(self.empty)) * cache[self.initial]


def models(p):
    return Engine(p).models()


def count(p):
    return Engine(p).count()
