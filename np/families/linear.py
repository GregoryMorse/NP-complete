"""Signed pseudo-Boolean rows with full Boolean-vector witnesses."""

from dataclasses import dataclass
from np.classic import BinaryILP, signed_bits, ilp_models, count as ilp_count
from .common import Profile


@dataclass(frozen=True)
class PseudoBoolean(Profile):
    nvars: int
    matrix: tuple
    relations: tuple
    rhs: tuple
    coefficient_bits: int
    rhs_bits: int

    def __post_init__(self):
        checked = BinaryILP(
            self.nvars, self.matrix, self.rhs, self.coefficient_bits, self.rhs_bits
        )
        object.__setattr__(self, "matrix", checked.matrix)
        object.__setattr__(self, "rhs", checked.rhs)
        object.__setattr__(self, "relations", tuple(self.relations))
        if len(self.relations) != len(self.rhs) or any(
            op not in ("<=", ">=", "=") for op in self.relations
        ):
            raise ValueError("one <=, >= or = relation per row required")

    @property
    def parameters(self):
        n, m = self.nvars, len(self.rhs)
        return dict(
            n=n,
            m=m,
            nnz=sum(a != 0 for r in self.matrix for a in r),
            equalities=self.relations.count("="),
            lower_bounds=self.relations.count(">="),
            b_A=self.coefficient_bits,
            b_rhs=self.rhs_bits,
            integer_payload_bits=n * m * self.coefficient_bits + m * self.rhs_bits,
            relation_payload_bits=2 * m,
            representation="dense",
            signed=True,
            witness_bits=n,
        )

    def accepts(self, w):
        if (
            not isinstance(w, tuple)
            or len(w) != self.nvars
            or any(type(x) is not bool for x in w)
        ):
            return False
        for row, op, bound in zip(self.matrix, self.relations, self.rhs):
            value = sum(a * x for a, x in zip(row, w))
            if not (
                value <= bound
                if op == "<="
                else value >= bound
                if op == ">="
                else value == bound
            ):
                return False
        return True


def inequality_data(p):
    """Same witness vector; equalities produce two opposite inequalities."""
    rows, rhs = [], []
    for row, op, bound in zip(p.matrix, p.relations, p.rhs):
        if op in ("<=", "="):
            rows.append(row)
            rhs.append(bound)
        if op in (">=", "="):
            rows.append(tuple(-a for a in row))
            rhs.append(-bound)
    return tuple(rows), tuple(rhs)


def ilp_view(p):
    rows, rhs = inequality_data(p)
    return BinaryILP(
        p.nvars,
        rows,
        rhs,
        signed_bits(a for row in rows for a in row),
        signed_bits(rhs),
    )


def models(p):
    return ilp_models(ilp_view(p))


def count(p):
    return ilp_count(ilp_view(p))
