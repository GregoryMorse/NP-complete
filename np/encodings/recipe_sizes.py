"""Source-recipe gate accounting, including variadic OR fan-in."""

from .functional import ArithmeticCircuit


class Recipe(ArithmeticCircuit):
    def __init__(self, *args, **kwargs):
        self.or_inputs = 0
        super().__init__(*args, **kwargs)

    def or_gate(self, literals):
        literals = tuple(literals)
        if literals:
            self.or_inputs += len(literals)
        return super().or_gate(literals)


def environment(c):
    q = c.parameters
    B = int(c.false is not None)
    A, G, J, X, F, C, Z, S = (
        c.ops["and"],
        c.ops["or"],
        c.or_inputs,
        c.ops["xor"],
        c.ops["full_adder_bits"],
        c.ops["compare_and"],
        c.ops["compare_checks"],
        c.ops["split_or"],
    )
    U = q["m"] - B - J - G - 3 * A - 4 * X - 10 * F - 3 * C - Z - 3 * S
    V = q["L"] - B - 3 * J - G - 7 * A - 12 * X - 30 * F - 7 * C - 2 * Z - 6 * S
    return dict(
        I=c.inputs,
        B=B,
        A=A,
        G=G,
        J=J,
        X=X,
        F=F,
        C=C,
        Z=Z,
        S=S,
        U=U,
        V=V,
        **{"OUT_" + k: v for k, v in q.items()},
    )


def destination():
    n = "I+B+A+G+X+3*F+C+S"
    return dict(
        n=n,
        m="B+J+G+3*A+4*X+10*F+3*C+Z+U+3*S",
        L="B+3*J+G+7*A+12*X+30*F+7*C+2*Z+V+6*S",
        k="OUT_k",
        k_bound="OUT_k_bound",
        variable_id_bits="max(1,bit_length(" + n + "))",
        witness_bits=n,
    )
