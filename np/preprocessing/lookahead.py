"""Bounded look-ahead with reverse-unit-propagation clauses."""

from collections import defaultdict, deque

from np.model import CNF, Clause


class _BudgetExhausted(Exception):
    pass


class _Propagation:
    def __init__(self, problem, work):
        self.remaining = work
        self.occurrences = defaultdict(list)
        self.units = []
        self.short_clauses = set()
        self.empty = False
        for clause in problem.clauses:
            row = tuple(dict.fromkeys(clause))
            values = set(row)
            if any(-literal in values for literal in row):
                continue
            if len(row) <= 2:
                self.short_clauses.add(tuple(sorted(row, key=abs)))
            if not row:
                self.empty = True
            elif len(row) == 1:
                self.units.append(row[0])
            else:
                for literal in row:
                    self.occurrences[literal].append(row)

    def residual(self, row, assigned):
        self.remaining -= len(row)
        if self.remaining < 0:
            raise _BudgetExhausted
        if any(value in assigned for value in row):
            return None
        return [value for value in row if -value not in assigned]

    def close(self, base, assumptions):
        assigned = set(base)
        pending = deque(assumptions)
        while pending:
            literal = pending.popleft()
            if -literal in assigned:
                return None
            if literal in assigned:
                continue
            assigned.add(literal)
            for row in self.occurrences.get(-literal, ()):
                open_literals = self.residual(row, assigned)
                if open_literals is None:
                    continue
                if not open_literals:
                    return None
                if len(open_literals) == 1:
                    pending.append(open_literals[0])
        return assigned

    def secondary(self, base, assigned):
        """Choose a variable from a short residual clause affected by the branch."""
        best = None
        for literal in sorted(assigned - base, key=abs):
            for row in self.occurrences.get(-literal, ()):
                open_literals = self.residual(row, assigned)
                if open_literals:
                    choice = len(open_literals), min(map(abs, open_literals))
                    if best is None or choice < best:
                        best = choice
        return None if best is None else best[1]


def lookahead_lemmas(
    problem: CNF, *, depth=1, max_variables=32, max_work=200_000, max_added=256,
) -> tuple[Clause, ...]:
    """Probe both polarities and optionally one secondary variable per branch."""
    if depth not in (1, 2):
        raise ValueError("look-ahead depth must be one or two")
    if min(max_variables, max_work, max_added) < 0:
        raise ValueError("look-ahead limits must be nonnegative")
    if not max_variables or not max_work or not max_added:
        return ()
    propagation = _Propagation(problem, max_work)
    learned = []
    known = propagation.short_clauses

    def add(*literals):
        row = tuple(sorted(literals, key=abs))
        if row not in known:
            if len(learned) >= max_added:
                raise _BudgetExhausted
            learned.append(row)
            known.add(row)

    def branch(literal):
        assigned = propagation.close(root, (literal,))
        if depth == 1 or assigned is None:
            return assigned
        secondary = propagation.secondary(root, assigned)
        if secondary is None:
            return assigned
        positive = propagation.close(assigned, (secondary,))
        negative = propagation.close(assigned, (-secondary,))
        if positive is None:
            add(-literal, -secondary)
        if negative is None:
            add(-literal, secondary)
        if positive is None or negative is None:
            return positive if negative is None else negative
        return assigned

    try:
        if propagation.empty:
            return ()
        root = propagation.close((), propagation.units)
        if root is None:
            return ((),)
        variables = {abs(lit) for lit in propagation.occurrences} - {abs(lit) for lit in root}
        candidates = sorted(variables, key=lambda v: (
            -len(propagation.occurrences.get(v, ())) - len(propagation.occurrences.get(-v, ())), v,
        ))
        for variable in candidates[:max_variables]:
            positive = branch(variable)
            negative = branch(-variable)
            if positive is None:
                add(-variable)
            if negative is None:
                add(variable)
            if positive is None and negative is None:
                add()
                break
            if positive is None or negative is None:
                continue
            common = (positive & negative) - root
            for literal in sorted(common, key=abs):
                add(-variable, literal)
                add(variable, literal)
                add(literal)
            for assumption, assigned in ((variable, positive), (-variable, negative)):
                # Keep a few conditional reasons beyond the shared consequences.
                others = assigned - root - common - {assumption}
                for literal in sorted(others, key=abs)[:4]:
                    add(-assumption, literal)
    except _BudgetExhausted:
        pass
    return tuple(learned)
