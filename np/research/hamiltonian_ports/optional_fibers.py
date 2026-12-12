"""Count and rank optional H03D/H06D tours without changing the registered graphs.

Use OptionalPorts for the raw, possibly nonuniform fibers. counted() only
exports a Reduction when it can justify a common positive factor.
"""

from collections import Counter
from itertools import combinations, product
from math import comb, prod

from np.hamiltonian import (_encode_ports, _logical_cycle, cnf_to_directed_cycle,
                            cnf_to_undirected_cycle)
from np.model import CNF
from np.reductions import Reduction, count_factor
from np.research.maxsat.clause_frontier import minimal_rows
from np.routing import build_path
from .terminal import LC, TSP, UHC, TAILS, tail


def weight(p, word):
    """Unsatisfied clauses contribute zero, the empty product is one."""
    if len(word) != p.nvars or any(type(x) is not bool for x in word):
        raise ValueError('expected a Boolean value for every declared variable')
    return prod(sum(word[abs(x)-1] == (x > 0) for x in row) for row in p.clauses)


def block_factor(p):
    """Recognize a partition into signed pairwise exactly-one encodings.

    Consume one long clause and its binary exclusions at a time. Remaining
    binary clauses must pair with their complements. No need to search over
    overlapping variable sets. Preserve repeated occurrences and rows.
    """
    if any(not row for row in p.clauses):
        return 1  # Empty domain in both spaces.
    binaries = Counter(tuple(sorted(row)) for row in p.clauses if len(row) == 2)
    power = 0
    for row in p.clauses:
        if len(row) < 3:
            continue
        if comb(len(row), 2) > len(p.clauses):
            return None
        for a, b in combinations(row, 2):
            key = tuple(sorted((-a, -b)))
            if not binaries[key]:
                return None
            binaries[key] -= 1
        power += comb(len(row)-1, 2)
    for (a, b), n in binaries.items():
        opposite = (-b, -a)
        if n != binaries[opposite] or ((a, b) == opposite and n % 2):
            return None
    return 1 << power


def certified_factor(p):
    """Fallback truth table uses at most 10 active variables, ignoring free bits."""
    factor = block_factor(p)
    if factor is not None:
        return factor
    support = sorted({abs(x) for row in p.clauses for x in row})
    if len(support) > 10:
        return None
    for values in product((False, True), repeat=len(support)):
        bits = dict(zip(support, values))
        q = prod(sum(bits[abs(x)] == (x > 0) for x in row) for row in p.clauses)
        if q and factor is not None and q != factor:
            return None
        if q:
            factor = q
    return factor or 1


class OptionalPorts:
    """Rank the selected occurrence in each raw clause, first clause least significant."""

    def __init__(self, p: CNF, *, undirected=False, source_id='sat'):
        constructor = cnf_to_undirected_cycle if undirected else cnf_to_directed_cycle
        self.route = constructor(p, source_id=source_id, parsimonious=False)
        self.layout = self.route.metadata or {}
        self.slots = []
        self.predecessors = {}
        if p.nvars and not any(not row for row in p.clauses):
            next_slot = Counter()
            for row in p.clauses:
                positions = []
                for x in row:
                    v = abs(x)
                    i = next_slot[v]
                    next_slot[v] += 1
                    positions.append((v, i))
                    self.predecessors[self.layout['rows'][v][3*i + (1 if x > 0 else 2)]] = (v, i)
                self.slots.append(positions)

    def _choices(self, word):
        for row, positions in zip(self.route.source.clauses, self.slots, strict=True):
            yield [pos for x, pos in zip(row, positions) if word[abs(x)-1] == (x > 0)]

    def encode(self, word, tag=0):
        if not self.route.source.accepts(word):
            raise ValueError('invalid SAT witness')
        if type(tag) is not int or tag < 0:
            raise ValueError('expected a nonnegative integer tag')
        chosen = []
        for options in self._choices(word):
            tag, digit = divmod(tag, len(options))
            chosen.append(options[digit])
        if tag:
            raise ValueError('tag outside the fiber of this assignment')
        if not word:
            return tuple(range(self.route.target.nvertices))
        return _encode_ports(self.route.target, self.layout, (None, *word), chosen)

    def decode(self, tour):
        word = self.route.decode(tour)
        if not word:
            return (), 0
        path = _logical_cycle(tour, self.layout)
        before = {v: path[i-1] for i, v in enumerate(path)}
        tag, scale = 0, 1
        for c, options in zip(self.layout['clause_vertices'], self._choices(word), strict=True):
            tag += scale * options.index(self.predecessors[before[c]])
            scale *= len(options)
        return word, tag

    def counted(self):
        r = self.route
        q = certified_factor(r.source)
        if q is None:
            raise ValueError('no certified uniform factor for this tape')
        return Reduction(r.id + '-counted', r.source_id, r.target_id, r.source, r.target,
                         'bijective' if q == 1 else 'constant_factor', r.predicted_size,
                         r.decode, self.encode, {'count_factor': q}, self.encode, self.decode)


def through_prefix(prefix, endpoint, *, metric=False):
    """Use the reduced tape and retain the factor through an exact graph suffix."""
    if (prefix.counting != 'bijective' or prefix.encode is None
            or prefix.target_id not in ('sat', '3sat') or not isinstance(prefix.target, CNF)
            or (prefix.target_id == '3sat' and not prefix.target.is_3cnf)):
        raise ValueError('expected a bijective SAT or 3SAT prefix')
    if endpoint not in TAILS:
        raise ValueError('unsupported graph endpoint')
    p = prefix.target
    tape = CNF(p.nvars, minimal_rows(p), p.width_bound)
    ports = OptionalPorts(tape, undirected=endpoint in (UHC, LC, TSP)).counted()
    last = build_path(ports.target_id, tail(endpoint, metric), ports.target)
    if last.counting != 'bijective' or last.encode is None:
        raise ValueError('expected a bijective suffix')

    def encode(w, tag):
        return last.encode(ports.encode_tagged(prefix.encode(w), tag))

    def decode(y):
        word, tag = ports.decode_tagged(last.decode(y))
        return prefix.decode(word), tag

    return Reduction(f'{prefix.id}>{ports.id}>{last.id}', prefix.source_id, endpoint,
                     prefix.source, last.target, ports.counting, last.predicted_size,
                     lambda y: decode(y)[0], lambda w: encode(w, 0),
                     {'count_factor': count_factor(ports)}, encode, decode)
