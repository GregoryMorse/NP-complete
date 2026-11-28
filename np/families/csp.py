"""Explicit finite-domain positive tables; witnesses assign original labels."""

from dataclasses import dataclass
from .common import Profile
from . import table_engine


@dataclass(frozen=True)
class FiniteCSP(Profile):
    domains: tuple
    tables: tuple
    kind: str = "finite-csp"

    def __post_init__(self):
        if self.kind not in ("finite-csp", "binary-csp"):
            raise ValueError("finite or binary CSP relation required")
        raw_domains = tuple(tuple(d) for d in self.domains)
        if any(type(a) is not int or a < 0 for d in raw_domains for a in d):
            raise ValueError("domain labels are explicit nonnegative integers")
        domains = tuple(tuple(sorted(set(d))) for d in raw_domains)
        object.__setattr__(self, "domains", domains)
        tables = []
        for scope, raw in self.tables:
            scope = tuple(scope)
            rows = tuple(tuple(row) for row in raw)
            if any(type(v) is not int or not 0 <= v < len(domains) for v in scope):
                raise ValueError("scope variable outside universe")
            if any(len(row) != len(scope) for row in rows):
                raise ValueError("table tuple arity")
            if any(
                type(a) is not int or a not in domains[v]
                for row in rows
                for v, a in zip(scope, row)
            ):
                raise ValueError("table value outside domain")
            unique = tuple(dict.fromkeys(scope))
            positions = tuple(scope.index(v) for v in unique)
            rows = tuple(
                sorted(
                    {
                        tuple(row[j] for j in positions)
                        for row in rows
                        if all(
                            row[j] == row[scope.index(v)] for j, v in enumerate(scope)
                        )
                    }
                )
            )
            if self.kind == "binary-csp" and len(unique) > 2:
                raise ValueError("binary CSP has arity at most two")
            tables.append((unique, rows))
        object.__setattr__(self, "tables", tuple(tables))

    @property
    def parameters(self):
        return csp_parameters(self.domains, self.tables, self.kind)

    def accepts(self, w):
        return (
            isinstance(w, tuple)
            and len(w) == len(self.domains)
            and all(type(a) is int and a in d for a, d in zip(w, self.domains))
            and all(tuple(w[v] for v in scope) in rows for scope, rows in self.tables)
        )


def csp_parameters(domains, tables, kind):
    sizes = tuple(map(len, domains))
    bits = tuple(max(1, max(d, default=0).bit_length()) for d in domains)
    n = len(domains)
    vb = max(1, (n - 1).bit_length())
    return dict(
        n=n,
        domain_sizes=sizes,
        D=sum(sizes),
        d_max=max(sizes, default=0),
        c=len(tables),
        r_max=max((len(s) for s, _ in tables), default=0),
        T=sum(len(rows) for _, rows in tables),
        I=sum(len(s) for s, _ in tables),
        table_entries=sum(len(s) * len(rows) for s, rows in tables),
        value_bits=bits,
        variable_id_bits=vb,
        domain_payload_bits=sum(d * b for d, b in zip(sizes, bits)),
        table_payload_bits=sum(
            len(s) * vb + len(rows) * sum(bits[v] for v in s) for s, rows in tables
        ),
        witness_bits=sum(bits),
        kind=kind,
        representation="explicit_positive_tables",
    )


def engine_view(p):
    index = tuple({a: j for j, a in enumerate(d)} for d in p.domains)
    domains = tuple((1 << len(d)) - 1 for d in p.domains)
    tables = tuple(
        (scope, tuple(tuple(index[v][a] for v, a in zip(scope, row)) for row in rows))
        for scope, rows in p.tables
    )
    return domains, tables


def models(p):
    for w in table_engine.models(*engine_view(p)):
        yield tuple(d[j] for d, j in zip(p.domains, w))


def count(p):
    return table_engine.count(*engine_view(p))
