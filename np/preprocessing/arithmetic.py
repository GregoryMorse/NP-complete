"""Recover bounded arithmetic relations and learn clauses by resolution."""

from collections import defaultdict
from dataclasses import dataclass
from itertools import combinations, islice, product

from np.model import CNF, Clause


@dataclass(frozen=True)
class ArithmeticLemmas:
    additions: tuple[Clause, ...]
    consequences: tuple[Clause, ...]
    xor_relations: int = 0
    parity_links: int = 0
    full_adders: int = 0
    gaussian_rows: int = 0

    @property
    def solver_clauses(self):
        """Keep consequences and units, since some DRAT checkers ignore unit deletions."""
        targets = set(self.consequences)
        return tuple(row for row in self.additions if len(row) <= 1 or row in targets)


def _canonical(literals):
    values = set(literals)
    if any(-literal in values for literal in values):
        return None
    return tuple(sorted(values, key=abs))


def _short_rows(problem):
    rows = defaultdict(set)
    for clause in problem.clauses:
        if not 2 <= len(clause) <= 4 or len({abs(lit) for lit in clause}) != len(clause):
            continue
        row = tuple(sorted(clause, key=abs))
        rows[tuple(map(abs, row))].add(row)
    return rows


def _parity_classes(rows):
    groups = ([], [])
    for row in sorted(rows):
        groups[sum(lit < 0 for lit in row) % 2].append(row)
    return groups


def _parity_links(affine):
    anchors = {}
    for ports, parity, rows in affine:
        if len(ports) < 3:
            continue
        for index, bit in enumerate(ports):
            shared = ports[:index] + ports[index + 1:]
            first = anchors.setdefault(shared, (bit, parity, rows))
            old_bit, old_parity, old_rows = first
            if first != (bit, parity, rows):
                if old_bit == bit:
                    yield (*old_rows, *rows), ports, ((),)
                    continue
                elif parity == old_parity:
                    targets = ((old_bit, -bit), (-old_bit, bit))
                else:
                    targets = ((old_bit, bit), (-old_bit, -bit))
                yield (*old_rows, *rows), shared, targets


def _majority_candidates(outside, extensions):
    for inputs in combinations(outside, 3):
        pairs = tuple(combinations(inputs, 2))
        carries = set.intersection(*(extensions[pair] for pair in pairs)) - set(outside)
        for carry in sorted(carries):
            yield carry, tuple(tuple(sorted((*pair, carry))) for pair in pairs)


def _compact_adder_fragments(groups, external_pairs, extensions):
    for axes, sockets in sorted(extensions.items()):
        if len(sockets) < 4:
            continue
        for pivot, carry in (axes, axes[::-1]):
            pairs = external_pairs.get(pivot)
            if not pairs:
                continue
            # A compact adder has four ternaries sharing its pivot and carry.
            # Start there so unrelated triples on a high-fanout wire stay unpaired.
            if len(sockets) * (len(sockets) - 1) // 2 < len(pairs):
                eligible = [pair for pair in combinations(sorted(sockets), 2) if pair in pairs]
            else:
                eligible = [pair for pair in sorted(pairs) if all(bit in sockets for bit in pair)]
            for left, right in combinations(eligible, 2):
                if set(left) & set(right):
                    yield None
                    continue
                outside = tuple(sorted((*left, *right)))
                keys = (pairs[left], pairs[right],
                        *(tuple(sorted((pivot, carry, bit))) for bit in outside))
                rows = tuple(row for key in keys for row in sorted(groups[key]))
                yield pivot, outside, carry, rows


def _adder_fragments(groups, triples, xor_supports):
    """Find compact joint adders and parity-plus-majority adders."""
    external_pairs = defaultdict(dict)
    xor_triples = defaultdict(list)
    extensions = defaultdict(set)
    for ports in triples:
        for bit in ports:
            pair = tuple(other for other in ports if other != bit)
            external_pairs[bit][pair] = ports
            if ports in xor_supports:
                xor_triples[bit].append(ports)
    for ports in groups:
        if len(ports) == 3:
            for pair in combinations(ports, 2):
                extensions[pair].update(set(ports) - set(pair))
    yield from _compact_adder_fragments(groups, external_pairs, extensions)
    for outside in sorted(support for support in xor_supports if len(support) == 4):
        for carry, keys in _majority_candidates(outside, extensions):
            rows = tuple(row for key in (outside, *keys) for row in sorted(groups[key]))
            yield None, outside, carry, rows
    for pivot, supports in xor_triples.items():
        for left, right in combinations(supports, 2):
            yield None
            if len(set(left) & set(right)) != 1:
                continue
            outside = tuple(sorted((set(left) | set(right)) - {pivot}))
            for carry, keys in _majority_candidates(outside, extensions):
                if carry != pivot:
                    rows = tuple(row for key in (left, right, *keys) for row in sorted(groups[key]))
                    yield pivot, outside, carry, rows


def _adder_ports(pivot, outside, carry, rows):
    internal = () if pivot is None else (pivot,)
    ports = tuple(sorted((*outside, *internal, carry)))
    index = {var: offset for offset, var in enumerate(ports)}
    clauses = [tuple((index[abs(lit)], lit > 0) for lit in row) for row in rows]
    worlds = tuple(
        word for word in product((False, True), repeat=len(ports))
        if all(any(word[i] == sign for i, sign in clause) for clause in clauses)
    )
    if len(worlds) != 8:
        return None
    for sum_bit in reversed(outside):
        inputs = tuple(bit for bit in outside if bit != sum_bit)
        input_words = [tuple(word[index[var]] for var in inputs) for word in worlds]
        if len(set(input_words)) != 8:
            continue
        for signs in product((False, True), repeat=3):
            amounts = [sum(bit != sign for bit, sign in zip(word, signs)) for word in input_words]
            flip_sum = worlds[0][index[sum_bit]] != bool(amounts[0] % 2)
            flip_carry = worlds[0][index[carry]] != bool(amounts[0] // 2)
            if all(
                (word[index[sum_bit]] != flip_sum) + 2 * (word[index[carry]] != flip_carry) == amount
                for word, amount in zip(worlds, amounts)
            ):
                return (
                    -sum_bit if flip_sum else sum_bit,
                    -carry if flip_carry else carry,
                    tuple(-var if sign else var for var, sign in zip(inputs, signs)),
                )
    return None


def _resolution_proof(rows, eliminate, targets):
    """Eliminate a few local variables, then keep ancestors of the requested rows."""
    live = set(rows)
    known = set(live)
    reasons = {}
    for pivot in eliminate:
        positive = [row for row in sorted(live) if pivot in row]
        negative = [row for row in sorted(live) if -pivot in row]
        live.difference_update(positive)
        live.difference_update(negative)
        for left, right in product(positive, negative):
            resolvent = _canonical(
                [lit for lit in left if lit != pivot] + [lit for lit in right if lit != -pivot]
            )
            if resolvent is None:
                continue
            live.add(resolvent)
            if resolvent not in known:
                reasons[resolvent] = left, right
                known.add(resolvent)
    learned = set(targets) & live
    needed = set(learned)
    pending = list(learned)
    while pending:
        for parent in reasons.get(pending.pop(), ()):
            if parent not in needed:
                needed.add(parent)
                pending.append(parent)
    return tuple(row for row in reasons if row in needed), tuple(sorted(learned))


def _parity_clauses(ports, parity):
    return tuple(
        tuple(-var if value else var for var, value in zip(ports, values))
        for values in product((False, True), repeat=len(ports))
        if sum(values) % 2 != parity
    )


def _gaussian_elimination(affine, known, learn, max_steps):
    """Build a sparse echelon basis, certifying the bounded-width row sums."""
    basis = {}
    steps = reductions = 0
    for ports, parity, clauses in sorted(affine, key=lambda row: (len(row[0]), row[:2])):
        while ports:
            if () in known or steps >= max_steps:
                return reductions
            pivot = ports[0]
            if pivot not in basis:
                basis[pivot] = ports, parity, clauses
                break
            steps += 1
            other, right_hand_side, other_clauses = basis[pivot]
            shared = tuple(sorted(set(ports) & set(other)))
            remainder = tuple(sorted(set(ports) ^ set(other)))
            if len(remainder) > 4 or len(shared) + len(remainder) > 6:
                break
            parity ^= right_hand_side
            targets = _parity_clauses(remainder, parity)
            reductions += learn(((clauses + other_clauses, shared, targets),))
            if any(row not in known for row in targets):
                break  # The proof budget can prevent a row from entering the basis.
            ports, clauses = remainder, targets
    return reductions


def arithmetic_lemmas(
    problem: CNF, *, local=True, gaussian=False, max_candidates=2000, max_added=4096,
) -> ArithmeticLemmas:
    """Return ordered RUP additions and the useful consequences for search."""
    if max_candidates < 0 or max_added < 0:
        raise ValueError("arithmetic limits must be nonnegative")
    if not max_candidates or not max_added:
        return ArithmeticLemmas((), ())
    groups = _short_rows(problem)
    affine = []
    triples = []
    for ports, rows in sorted(groups.items()):
        classes = _parity_classes(rows)
        for forbidden, matching in enumerate(classes):
            if len(matching) == 1 << (len(ports) - 1):
                affine.append((ports, 1 - forbidden, tuple(matching)))
        if len(ports) == 3 and max(map(len, classes)) >= 3:
            triples.append(ports)
    known = {row for rows in groups.values() for row in rows}
    known.update(clause for clause in problem.clauses if len(clause) <= 1)
    additions = []
    consequences = {}

    def learn(derivations):
        proof = {}
        learned = set()
        for rows, eliminate, targets in derivations:
            targets = tuple(sorted(row for literals in targets if (row := _canonical(literals)) not in known))
            if not targets:
                continue
            steps, found = _resolution_proof(rows, eliminate, targets)
            proof.update((row, None) for row in steps if row not in known)
            learned.update(found)
        if not learned or len(additions) + len(proof) > max_added:
            return False
        additions.extend(proof)
        known.update(proof)
        consequences.update((row, None) for row in sorted(learned))
        return True

    gaussian_rows = 0
    if gaussian:
        units = [((abs(row[0]),), int(row[0] > 0), (row,))
                 for row in problem.clauses if len(row) == 1]
        gaussian_rows = _gaussian_elimination(affine + units, known, learn, max_candidates)

    links = 0
    adders = 0
    xor_supports = {ports for ports, _, _ in affine}
    if local and () not in known:
        links = sum(learn((derivation,)) for derivation in islice(_parity_links(affine), max_candidates))
    fragments = _adder_fragments(groups, triples, xor_supports) if local else ()
    for fragment in islice(fragments, max_candidates):
        if len(additions) >= max_added or () in known:
            break
        if fragment is None:
            continue
        pivot, outside, carry, rows = fragment
        ports = _adder_ports(pivot, outside, carry, rows)
        if ports is None:
            continue
        sum_lit, carry_lit, inputs = ports
        internal = () if pivot is None else (pivot,)
        adders += learn(
            (rows, (*internal, *(abs(other) for other in inputs if other != bit)),
             ((sum_lit, carry_lit, -bit), (-sum_lit, -carry_lit, bit)))
            for bit in inputs
        )
    if additions:
        # Do not add and later delete a clause already in the original formula.
        # An original spelling with repeated literals represents the same row.
        proof_rows = {frozenset(row): row for row in additions}
        for clause in problem.clauses:
            proof_rows.pop(frozenset(clause), None)
        additions = tuple(proof_rows.values())
    return ArithmeticLemmas(tuple(additions), tuple(consequences), len(affine), links, adders, gaussian_rows)
