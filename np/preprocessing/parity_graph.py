"""An experimental graph solver for XOR components embedded in ordinary CNF.

A refutation here is a list of parity equations implied by input clauses.
It has its own checker and cannot be submitted as a DRAT proof.
"""
from dataclasses import dataclass
from itertools import product

from np.model import Assignment, CNF
from np.preprocessing.affine import equations

Equation = tuple[tuple[int, ...], int]


@dataclass(frozen=True)
class Answer:
    # Both fields empty means UNKNOWN. A zero-variable SAT model is ().
    model: Assignment | None = None
    refutation: tuple[Equation, ...] = ()


def solve(p: CNF) -> Answer:
    """Recover a graph with one vertex per equation and one edge per variable."""
    eqs = [((), 0), *equations(p)]
    # An edge occurring just once joins the unconstrained vertex 0.
    # XORing endpoint IDs lets us find the other endpoint in constant time.
    ends = [0] * (p.nvars + 1)
    degree = bytearray(p.nvars + 1)
    loose = []
    for i, (support, _) in enumerate(eqs):
        for v in support:
            if degree[v] < 3:
                degree[v] += 1
            ends[v] ^= i
    for v, d in enumerate(degree):
        if d == 1:
            loose.append(v)
    eqs[0] = (tuple(loose), 0)

    bit = [rhs for _, rhs in eqs]
    model = [False] * (p.nvars + 1)
    edge = [-1] * len(eqs)
    for root in range(len(eqs)):
        if edge[root] >= 0:
            continue
        edge[root] = 0
        order = [root]
        closed = bool(root)
        for i in order:
            for v in eqs[i][0]:
                if degree[v] > 2:
                    # An unsupported hyperedge can invalidate this component's
                    # charge test, but cannot affect disjoint closed components.
                    closed = False
                    continue
                other = ends[v] ^ i
                if edge[other] < 0:
                    edge[other] = v
                    order.append(other)
        # Non-tree edges stay false. Satisfy each child through its parent
        # edge. A closed component leaves precisely its total charge at root.
        for child in reversed(order[1:]):
            if bit[child]:
                v = edge[child]
                model[v] = True
                bit[ends[v] ^ child] ^= 1
        if closed and bit[root]:
            return Answer(refutation=tuple(eqs[i] for i in order))

    candidate = tuple(model[1:])
    return Answer(model=candidate) if p.accepts(candidate) else Answer()


def check_refutation(p: CNF, proof: tuple[Equation, ...]) -> bool:
    """Independent replay with no graph reconstruction or call to equations()."""
    clauses = {tuple(sorted(c, key=abs)) for c in p.clauses if 1 <= len(c) <= 3}
    odd = set()
    charge = 0
    for support, rhs in proof:
        if not 1 <= len(support) <= 3 or type(rhs) is not int or rhs not in (0, 1):
            return False
        if any(type(v) is not int or v < 1 or v > p.nvars for v in support):
            return False
        if tuple(sorted(set(support))) != support:
            return False
        for bits in product((0, 1), repeat=len(support)):
            if sum(bits) % 2 == rhs:
                continue
            # This precise input clause forbids the wrong local valuation.
            clause = tuple(-v if b else v for v, b in zip(support, bits))
            if clause not in clauses:
                return False
        odd.symmetric_difference_update(support)
        charge ^= rhs
    return not odd and charge == 1
