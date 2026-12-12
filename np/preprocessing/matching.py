"""Recover assignment constraints from CNF and certify Hall deductions."""

from collections import defaultdict
from dataclasses import dataclass
from itertools import combinations

from np.families.all_different import matching
from np.families.obstructions import strongly_connected
from np.model import CNF, Clause


@dataclass(frozen=True)
class MatchingLemmas:
    additions: tuple[Clause, ...] = ()
    solver_clauses: tuple[Clause, ...] = ()
    rows: int = 0
    columns: int = 0
    unsupported: int = 0
    largest_hall: int = 0
    skipped: int = 0
    path_mutexes: int = 0


def _binary_paths(conflicts, remaining):
    implications = {lit: tuple(sorted(-peer for peer in peers)) for lit, peers in conflicts.items()}
    cache = {}

    def mutexes(literal):
        nonlocal remaining
        if literal in cache:
            return cache[literal]
        if not remaining or literal not in implications:
            return ()
        pending = [literal]
        reached = {literal}
        for antecedent in pending:
            if not remaining:
                break
            for consequent in implications.get(antecedent, ()):
                if not remaining:
                    break
                remaining -= 1
                if consequent not in reached:
                    reached.add(consequent)
                    pending.append(consequent)
        reached.remove(literal)
        cache[literal] = {-value for value in reached}
        return cache[literal]

    return mutexes


def _assignment_rows(problem, max_rows, max_width, max_path_steps):
    conflicts = defaultdict(set)
    for clause in problem.clauses:
        if len(clause) == 2 and abs(clause[0]) != abs(clause[1]):
            a, b = clause
            conflicts[-a].add(-b)
            conflicts[-b].add(-a)
    path = _binary_paths(conflicts, max_path_steps) if max_path_steps else None
    candidates = set()
    for clause in problem.clauses:
        if not 2 <= len(clause) <= max_width or len({abs(lit) for lit in clause}) != len(clause):
            continue
        if path is None and any(y not in conflicts.get(x, ()) for x, y in combinations(clause, 2)):
            continue
        if path is not None and any(lit not in conflicts for lit in clause):
            continue
        candidates.add(tuple(sorted(clause, key=abs)))
    used = set()
    rows = []
    for row in sorted(candidates, key=lambda row: (-len(row),
                                                   -sum(len(conflicts.get(lit, ())) for lit in row), row)):
        variables = set(map(abs, row))
        if used & variables:
            continue
        if path is None or all(y in conflicts.get(x, ()) or y in path(x) for x, y in combinations(row, 2)):
            rows.append(row)
            used.update(variables)
            if len(rows) == max_rows:
                break
    new_mutexes = 0
    if path is not None:
        values = {lit for row in rows for lit in row}
        for row in rows:
            for literal in row:
                for other in path(literal):
                    if other in values and other != literal and other not in conflicts[literal]:
                        conflicts[literal].add(other)
                        conflicts[other].add(literal)
                        new_mutexes += 1
    return rows, conflicts, new_mutexes


def _columns(rows, conflicts):
    """Partition choices into cliques of verified cross-row conflicts."""
    owner = {value: index for index, row in enumerate(rows) for value in row}
    unseen = set(owner)
    columns = {}
    count = 0
    for seed in sorted(owner, key=lambda value: (-len(conflicts[value]), abs(value))):
        if seed not in unseen:
            continue
        unseen.remove(seed)
        columns[seed] = count
        neighbors = (conflicts[seed] & unseen) - set(rows[owner[seed]])
        while neighbors:
            member = min(neighbors, key=abs)
            unseen.remove(member)
            columns[member] = count
            neighbors.intersection_update(conflicts[member])
            neighbors.difference_update(rows[owner[member]])
        count += 1
    return columns, count


def _values(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def _reachable(graph, starts):
    unseen = list(starts)
    reached = set(unseen)
    for node in unseen:
        for other in graph[node]:
            if other not in reached:
                reached.add(other)
                unseen.append(other)
    return reached


def _unsupported_edges(domains, witness, ncolumns):
    owner = {column: row for row, column in enumerate(witness)}
    arcs = tuple((column, other) for row, column in enumerate(witness)
                 for other in _values(domains[row] & ~(1 << column)))
    outgoing = [[] for _ in range(ncolumns)]
    incoming = [[] for _ in range(ncolumns)]
    for source, target in arcs:
        outgoing[source].append(target)
        incoming[target].append(source)
    free_reachable = _reachable(incoming, (i for i in range(ncolumns) if i not in owner))
    component = {value: i for i, group in enumerate(strongly_connected(ncolumns, arcs)) for value in group}
    hall_sets = {}
    for source, target in arcs:
        if target in free_reachable or component[source] == component[target]:
            continue
        if target not in hall_sets:
            hall_sets[target] = tuple(sorted(owner[value] for value in _reachable(outgoing, (target,))))
        yield owner[source], target, hall_sets[target]


def _minimal_deficiency(domains):
    rows = list(range(len(domains)))
    for row in range(len(domains)):
        remaining = [i for i in rows if i != row]
        if matching(domains[i] for i in remaining) is None:
            rows = remaining
    return tuple(rows)


class _CertificateBudget(Exception):
    pass


def _hall_proof(rows, condition, budget):
    """Refute all injective prefixes in one Hall set, under an optional edge."""
    if len({column for row in rows for _, column in row}) >= len(rows):
        raise RuntimeError("expected a Hall-deficient row set")
    ordered = tuple(sorted(rows, key=len))
    prefix = [] if condition is None else [-condition]
    steps = []

    def visit(index, occupied):
        nonlocal budget
        if not budget:
            raise _CertificateBudget
        budget -= 1
        for literal, column in ordered[index]:
            bit = 1 << column
            if occupied & bit:
                continue
            prefix.append(-literal)
            visit(index + 1, occupied | bit)
            prefix.pop()
        steps.append(tuple(sorted(prefix, key=abs)))

    try:
        visit(0, 0)
    except _CertificateBudget:
        return None
    return steps


def matching_lemmas(
    problem: CNF, *, max_rows=128, max_width=12, max_hall_rows=8, max_steps=4096, max_path_steps=0,
) -> MatchingLemmas:
    """Return matching deductions with a bounded RUP trace on the input variables."""
    if min(max_rows, max_width, max_hall_rows, max_steps, max_path_steps) < 0:
        raise ValueError("matching limits must be nonnegative")
    if not max_rows or not max_width or () in problem.clauses:
        return MatchingLemmas()
    rows, conflicts, mutexes = _assignment_rows(problem, max_rows, max_width, max_path_steps)
    if not rows:
        return MatchingLemmas()
    columns, ncolumns = _columns(rows, conflicts)
    disabled = {-clause[0] for clause in problem.clauses if len(clause) == 1}
    edges = tuple(tuple((literal, columns[literal]) for literal in row if literal not in disabled) for row in rows)
    domains = tuple(sum(1 << column for _, column in row) for row in edges)
    witness = matching(domains)
    additions = {}
    unsupported = largest = skipped = 0

    def certify(indices, condition=None, forbidden=None):
        nonlocal largest, skipped
        largest = max(largest, len(indices))
        if len(indices) > max_hall_rows or len(additions) >= max_steps:
            skipped += 1
            return
        remaining = tuple(tuple(edge for edge in edges[i] if edge[1] != forbidden) for i in indices)
        proof = _hall_proof(remaining, condition, max_steps - len(additions))
        if proof is None:
            skipped += 1
            return
        additions.update((clause, None) for clause in proof)

    if witness is None:
        certify(_minimal_deficiency(domains))
    else:
        for row, column, hall in _unsupported_edges(domains, witness, ncolumns):
            unsupported += 1
            literal = next(lit for lit, value in edges[row] if value == column)
            certify(hall, literal, column)
    if additions:
        # A clause from the input already supplies its proof premise.
        new_rows = {frozenset(row): row for row in additions}
        for clause in problem.clauses:
            new_rows.pop(frozenset(clause), None)
        additions = tuple(new_rows.values())
    # Keep units since DRAT checkers may ignore unit deletions.
    search = tuple(row for row in additions if len(row) <= 1)
    return MatchingLemmas(tuple(additions), search, len(rows), ncolumns, unsupported, largest, skipped, mutexes)
