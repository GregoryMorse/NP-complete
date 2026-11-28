"""Functional CNF verifier circuits with unique full auxiliary extensions.

The arithmetic backend counts operations without emitting CNF or evaluating
models. Its gate-cost algebra is checked separately against actual emission.
"""

from collections import Counter
from itertools import combinations
from np.circuits import CircuitCNF
from np.classic import _reduction
from np.families.models import Coloring, MaxSAT, WeightedMaxSAT, SteinerTree, STPath
from np.rubin import HamiltonianPath


class ArithmeticCircuit:
    def __init__(self, inputs, *, width_three=False, constant=True):
        self.inputs = inputs
        self.next_variable = inputs + 1
        self.width_three = width_three
        self.m = self.L = self.k = 0
        self.ops = Counter()
        self.false = self.fresh() if constant else None
        if constant:
            self.clause((-self.false,))

    def fresh(self):
        v = self.next_variable
        self.next_variable += 1
        return v

    def clause(self, literals):
        w = len(tuple(literals))
        s = max(w - 3, 0) if self.width_three else 0
        self.next_variable += s
        self.m += 1 + 3 * s
        self.L += w + 6 * s
        self.k = max(self.k, min(w, 3) if self.width_three else w)
        self.ops["split_or"] += s

    def or_gate(self, inputs):
        inputs = tuple(inputs)
        if not inputs:
            return self.false
        out = self.fresh()
        d = len(inputs)
        self.clause((0,) * (d + 1))
        self.m += d
        self.L += 2 * d
        self.k = max(self.k, 2)
        self.ops["or"] += 1
        return out

    def and_gate(self, a, b):
        out = self.fresh()
        self.m += 3
        self.L += 7
        self.k = max(self.k, 3)
        self.ops["and"] += 1
        return out

    def xor_gate(self, a, b):
        out = self.fresh()
        self.m += 4
        self.L += 12
        self.k = max(self.k, 3)
        self.ops["xor"] += 1
        return out

    def add_words(self, left, right):
        w = len(left)
        if len(right) != w:
            raise ValueError("word width")
        first = self.next_variable
        self.next_variable += 3 * w
        self.m += 10 * w
        self.L += 30 * w
        self.k = max(self.k, 3 if w else 0)
        self.ops["full_adder_bits"] += w
        return tuple(first + 3 * i + 1 for i in range(w))

    def at_most_constant(self, word, bound):
        w = len(word)
        if not 0 <= bound < (1 << w):
            raise ValueError("comparison constant")
        g = max(w - 1, 0)
        z = w - bound.bit_count()
        self.next_variable += g
        self.m += 3 * g + z
        self.L += 7 * g + 2 * z
        self.k = max(self.k, 3 if g else 2 if z else 0)
        self.ops["compare_and"] += g
        self.ops["compare_checks"] += z

    @property
    def parameters(self):
        n = self.next_variable - 1
        return dict(
            n=n,
            m=self.m,
            L=self.L,
            k=self.k,
            k_bound=None,
            variable_id_bits=max(1, n.bit_length()),
            witness_bits=n,
        )


def weighted_word(c, terms):
    terms = [(x, a) for x, a in terms if a]
    total = sum(a for x, a in terms)
    w = max(1, total.bit_length())
    word = (c.false,) * w
    for literal, a in terms:
        word = c.add_words(
            word, tuple(literal if a & (1 << i) else c.false for i in range(w))
        )
    return word, total


def upper(c, terms, bound):
    total = sum(a for x, a in terms)
    if bound < 0:
        c.clause(())
        return
    if bound >= total:
        return
    word, _ = weighted_word(c, terms)
    c.at_most_constant(word, bound)


def equal(c, terms, target):
    total = sum(a for x, a in terms)
    if not 0 <= target <= total:
        c.clause(())
        return
    word, _ = weighted_word(c, terms)
    c.at_most_constant(word, target)
    c.at_most_constant(tuple(-x for x in word), (1 << len(word)) - 1 - target)


def words_equal(c, a, b):
    return -c.or_gate(tuple(c.xor_gate(x, y) for x, y in zip(a, b)))


def _constant(backend, true):
    c = backend(0, constant=False)
    if not true:
        c.clause(())
    return c, lambda w: (), lambda w: ()


def plan(p, backend, *, source_id, width_three=False):
    from np.lab import relation_ids

    if source_id not in relation_ids(p):
        raise ValueError("source ID does not match verifier witness relation")
    if isinstance(p, (HamiltonianPath, STPath)):
        graph = p.graph
        n = graph.nvertices
        if n <= 1:
            path = tuple(range(n))
            true = p.accepts(path)
            c, _, _ = _constant(backend, true)
            return c, lambda w: (), lambda w: path
        if not graph.edges or isinstance(p, STPath) and p.start == p.end:
            return _constant(backend, False)
        c = backend(n * n, width_three=width_three, constant=False)
        var = lambda pos, v: 1 + pos * n + v
        for pos in range(n):
            c.clause(tuple(var(pos, v) for v in range(n)))
            for a, b in combinations(range(n), 2):
                c.clause((-var(pos, a), -var(pos, b)))
        for v in range(n):
            c.clause(tuple(var(pos, v) for pos in range(n)))
            for a, b in combinations(range(n), 2):
                c.clause((-var(a, v), -var(b, v)))
        adjacency = tuple(set(a) for a in graph.adjacency)
        for pos in range(n - 1):
            for a in range(n):
                for b in range(n):
                    if b not in adjacency[a]:
                        c.clause((-var(pos, a), -var(pos + 1, b)))
        if not graph.directed:
            for a in range(n):
                for b in range(a + 1):
                    c.clause((-var(0, a), -var(n - 1, b)))
        if isinstance(p, STPath):
            c.clause((var(0, p.start),))
            c.clause((var(n - 1, p.end),))
        return (
            c,
            lambda path: tuple(path[pos] == v for pos in range(n) for v in range(n)),
            lambda w: tuple(
                next(v for v in range(n) if w[pos * n + v]) for pos in range(n)
            ),
        )
    if isinstance(p, (MaxSAT, WeightedMaxSAT)):
        f = p.cnf
        if isinstance(p, MaxSAT) and p.threshold <= 0:
            return backend(f.nvars, constant=False), tuple, lambda w: w[: f.nvars]
        if isinstance(p, MaxSAT) and p.threshold > sum(bool(cl) for cl in f.clauses):
            return _constant(backend, False)
        if isinstance(p, WeightedMaxSAT) and any(
            h and not cl for h, cl in zip(p.hard, f.clauses)
        ):
            return _constant(backend, False)
        if (
            isinstance(p, WeightedMaxSAT)
            and sum(
                a for a, h, cl in zip(p.weights, p.hard, f.clauses) if not h and not cl
            )
            > p.budget
        ):
            return _constant(backend, False)
        c = backend(f.nvars, width_three=width_three)
        if isinstance(p, MaxSAT):
            terms = [(-c.or_gate(cl), 1) for cl in f.clauses]
            upper(c, terms, len(f.clauses) - p.threshold)
        else:
            empty = sum(
                a for a, h, cl in zip(p.weights, p.hard, f.clauses) if not h and not cl
            )
            terms = []
            active = p.budget - empty < sum(
                a for a, h, cl in zip(p.weights, p.hard, f.clauses) if not h and cl
            )
            for a, h, cl in zip(p.weights, p.hard, f.clauses):
                if h:
                    c.clause(cl)
                elif active and a and cl:
                    terms.append((-c.or_gate(cl), a))
            if active:
                upper(c, terms, p.budget - empty)
        return c, tuple, lambda w: w[: f.nvars]
    if isinstance(p, Coloring):
        n = p.graph.nvertices
        if not n:
            return _constant(backend, True)
        if not p.colors:
            return _constant(backend, False)
        if p.colors < n and len(p.graph.edges) == n * (n - 1) // 2:
            return _constant(backend, False)
        normalized = p.kind.startswith("normalized-")
        palette = min(n, p.colors) if normalized else p.colors
        w = max(1, (palette - 1).bit_length())
        c = backend(n * w, width_three=width_three)
        words = [tuple(1 + v * w + i for i in range(w)) for v in range(n)]
        if palette < (1 << w):
            for word in words:
                c.at_most_constant(word, palette - 1)
        for a, b in p.graph.edges:
            c.clause(
                (
                    c.or_gate(
                        tuple(c.xor_gate(x, y) for x, y in zip(words[a], words[b]))
                    ),
                )
            )
        for v, value in p.fixed:
            for i, x in enumerate(words[v]):
                c.clause((x if value & (1 << i) else -x,))
        if normalized:
            for x in words[0]:
                c.clause((-x,))
            incremented = []
            for v, word in enumerate(words):
                if v:
                    choices = [-c.or_gate(word)] + [
                        words_equal(c, old, word + (c.false,)) for old in incremented
                    ]
                    c.clause(choices)
                if v < n - 1:
                    incremented.append(
                        c.add_words(word + (c.false,), (-c.false,) + (c.false,) * w)
                    )
        return (
            c,
            lambda colors: tuple(
                bool(value & (1 << i)) for value in colors for i in range(w)
            ),
            lambda bits: tuple(
                sum(1 << i for i in range(w) if bits[v * w + i]) for v in range(n)
            ),
        )
    if isinstance(p, SteinerTree):
        n = p.graph.nvertices
        e = len(p.graph.edges)
        if not e:
            return _constant(backend, len(p.terminals) <= 1)
        if len(p.terminals) > 1:
            reached = {p.terminals[0]}
            stack = list(reached)
            adj = p.graph.adjacency
            while stack:
                for v in adj[stack.pop()]:
                    if v not in reached:
                        reached.add(v)
                        stack.append(v)
            if not set(p.terminals) <= reached:
                return _constant(backend, False)
        c = backend(e, width_three=width_three)
        incident = [[] for _ in range(n)]
        neighbors = [[] for _ in range(n)]
        for j, (a, b) in enumerate(p.graph.edges, 1):
            incident[a].append(j)
            incident[b].append(j)
            neighbors[a].append((b, j))
            neighbors[b].append((a, j))
        active = [
            -c.false if v in p.terminals else c.or_gate(incident[v]) for v in range(n)
        ]
        prefix = c.false
        roots = []
        for a in active:
            roots.append(c.and_gate(a, -prefix))
            prefix = c.or_gate((prefix, a))
        reach = roots
        for _ in range(n - 1):
            reach = [
                c.or_gate(
                    (reach[v],)
                    + tuple(c.and_gate(edge, reach[u]) for u, edge in neighbors[v])
                )
                for v in range(n)
            ]
        for a, r in zip(active, reach):
            c.clause((-a, r))
        equal(
            c,
            [(j, 1) for j in range(1, e + 1)]
            + [(-a, 1) for a in active]
            + [(prefix, 1)],
            n,
        )
        upper(c, [(j, a) for j, a in enumerate(p.weights, 1)], p.budget)
        return c, tuple, lambda w: w[:e]
    raise TypeError("unsupported verifier domain")


def domain_to_cnf(p, *, source_id, width_three=False):
    c, input_of, output_of = plan(
        p, CircuitCNF, source_id=source_id, width_three=width_three
    )
    target = c.finish()
    return _reduction(
        "domain_to_cnf",
        p,
        target,
        source_id,
        "3sat" if width_three else "sat",
        lambda w: c.evaluate(input_of(w)),
        output_of,
        source_id=source_id,
        width_three=width_three,
    )


def statistics(p, **options):
    c, _, _ = plan(p, ArithmeticCircuit, **options)
    return c.parameters, dict(c.ops)
