"""Exact-one, NAE and circuit satisfiability with explicit full witnesses."""

from dataclasses import dataclass
from itertools import product, combinations
from np.classic import _bits
from .common import Profile
from . import table_engine

TRIPLE_KINDS = (
    "1-in-3sat",
    "positive-1-in-3sat",
    "nae-3sat",
    "positive-nae-3sat",
    "normalized-nae-3sat",
    "normalized-positive-nae-3sat",
)


def zero_certificate(problem):
    """Cheap proved contradictions, never a call to a satisfiability solver."""
    if any(len(set(c)) == 1 for c in problem.clauses):
        return "one-literal-triple"
    if not problem.exact_one and problem.nvars >= 5:
        edges = {
            tuple(sorted(abs(x) for x in c))
            for c in problem.clauses
            if len({abs(x) for x in c}) == 3
            and (all(x > 0 for x in c) or all(x < 0 for x in c))
        }
        if set(combinations(range(1, 6), 3)) <= edges:
            return "complete-five-vertex-hypergraph"
    return None


@dataclass(frozen=True)
class TripleFormula(Profile):
    nvars: int
    clauses: tuple
    kind: str = "1-in-3sat"

    def __post_init__(self):
        if (
            type(self.nvars) is not int
            or self.nvars < 0
            or self.kind not in TRIPLE_KINDS
        ):
            raise ValueError("invalid Boolean triple relation")
        raw = tuple(tuple(c) for c in self.clauses)
        if any(
            len(c) != 3
            or any(type(x) is not int or x == 0 or abs(x) > self.nvars for x in c)
            for c in raw
        ):
            raise ValueError("triples need three valid nonzero literals")
        if self.positive and any(x < 0 for c in raw for x in c):
            raise ValueError("positive relation has no negated literals")
        if self.distinct and any(len(set(c)) != 3 for c in raw):
            raise ValueError("positive NAE hyperedges have three distinct vertices")
        object.__setattr__(self, "clauses", raw)

    @property
    def positive(self):
        return "positive-" in self.kind

    @property
    def distinct(self):
        return self.positive and "nae-" in self.kind

    @property
    def normalized(self):
        return self.kind.startswith("normalized-")

    @property
    def exact_one(self):
        return "1-in-" in self.kind

    @property
    def parameters(self):
        return dict(
            n=self.nvars,
            m=len(self.clauses),
            k=3 if self.clauses else 0,
            L=3 * len(self.clauses),
            kind=self.kind,
            positive=self.positive,
            distinct_variables=self.distinct,
            complementation="quotiented_first_false" if self.normalized else "retained",
            variable_id_bits=max(1, self.nvars.bit_length()),
            witness_bits=self.nvars,
        )

    def accepts(self, w):
        if not _bits(w, self.nvars) or self.normalized and w and w[0]:
            return False
        totals = [sum(w[abs(x) - 1] == (x > 0) for x in c) for c in self.clauses]
        return all(total == 1 if self.exact_one else 0 < total < 3 for total in totals)


def triple_tables(problem):
    tables = []
    for clause in problem.clauses:
        scope = tuple(sorted({abs(x) - 1 for x in clause}))
        columns = {v: i for i, v in enumerate(scope)}
        rows = []
        for values in product((0, 1), repeat=len(scope)):
            total = sum(bool(values[columns[abs(x) - 1]]) == (x > 0) for x in clause)
            if total == 1 if problem.exact_one else 0 < total < 3:
                rows.append(values)
        if len(rows) != (1 << len(scope)):
            tables.append((scope, tuple(rows)))
    domains = (
        (1,) + (3,) * (problem.nvars - 1)
        if problem.normalized and problem.nvars
        else (3,) * problem.nvars
    )
    return domains, tuple(tables)


def triple_models(problem):
    domains, tables = triple_tables(problem)
    return (tuple(bool(x) for x in w) for w in table_engine.models(domains, tables))


def triple_count(problem):
    return table_engine.count(*triple_tables(problem))


@dataclass(frozen=True)
class CircuitSAT(Profile):
    ninputs: int
    gates: tuple
    output: object

    def __post_init__(self):
        if type(self.ninputs) is not int or self.ninputs < 0:
            raise ValueError("nonnegative input count required")
        gates = tuple((op, tuple(args)) for op, args in self.gates)
        for i, (op, args) in enumerate(gates, self.ninputs):
            if op not in ("false", "true", "not", "and", "or", "xor"):
                raise ValueError("unsupported Boolean gate")
            if (
                op in ("false", "true")
                and args
                or op == "not"
                and len(args) != 1
                or op == "xor"
                and len(args) != 2
            ):
                raise ValueError("gate arity mismatch")
            if any(type(v) is not int or not 0 <= v < i for v in args):
                raise ValueError("gates must be topologically ordered")
        if type(self.output) is not bool and (
            type(self.output) is not int
            or not 0 <= self.output < self.ninputs + len(gates)
        ):
            raise ValueError(
                "output must be a valid node or an explicit Boolean constant"
            )
        object.__setattr__(self, "gates", gates)

    @property
    def parameters(self):
        n = self.ninputs
        g = len(self.gates)
        return dict(
            n=n,
            g=g,
            wires=sum(len(a) for _, a in self.gates),
            fan_in=max((len(a) for _, a in self.gates), default=0),
            output=self.output,
            output_kind="constant" if type(self.output) is bool else "node",
            node_id_bits=max(1, (n + g - 1).bit_length()),
            witness_bits=n,
        )

    def partial_output(self, values):
        nodes = list(values)
        for op, args in self.gates:
            a = [nodes[i] for i in args]
            if op == "false":
                value = False
            elif op == "true":
                value = True
            elif op == "not":
                value = None if a[0] is None else not a[0]
            elif op == "and":
                value = (
                    False if False in a else True if all(x is True for x in a) else None
                )
            elif op == "or":
                value = (
                    True if True in a else False if all(x is False for x in a) else None
                )
            else:
                value = None if None in a else a[0] != a[1]
            nodes.append(value)
        return self.output if type(self.output) is bool else nodes[self.output]

    def accepts(self, w):
        return _bits(w, self.ninputs) and self.partial_output(w) is True


def circuit_models(problem):
    def visit(values):
        value = problem.partial_output(values)
        if value is False:
            return
        if value is True:
            free = [i for i, v in enumerate(values) if v is None]
            for bits in product((False, True), repeat=len(free)):
                complete = list(values)
                for i, b in zip(free, bits):
                    complete[i] = b
                yield tuple(complete)
            return
        i = values.index(None)
        for b in (False, True):
            child = list(values)
            child[i] = b
            yield from visit(child)

    yield from visit([None] * problem.ninputs)


def circuit_count(problem):
    def visit(values):
        value = problem.partial_output(values)
        if value is False:
            return 0
        if value is True:
            return 1 << values.count(None)
        i = values.index(None)
        total = 0
        for b in (False, True):
            child = list(values)
            child[i] = b
            total += visit(child)
        return total

    return visit([None] * problem.ninputs)
