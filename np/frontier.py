"""Conservative Pareto filtering for exact nonnegative size polynomials.

Coefficient comparison is a sufficient dominance proof, not a complete
semialgebraic comparison procedure. Failure to certify keeps the alternative.
"""

from dataclasses import dataclass


@dataclass(frozen=True)
class Polynomial:
    """Terms (power_of_n, power_of_m, coefficient), over all n,m>=0."""
    terms: tuple[tuple[int, int, int], ...]

    def __post_init__(self):
        combined = {}
        for n_power, m_power, coefficient in self.terms:
            if any(type(x) is not int for x in (n_power, m_power, coefficient)):
                raise ValueError("integer exponents and coefficients required")
            if n_power < 0 or m_power < 0:
                raise ValueError("nonnegative exponents required")
            combined[n_power, m_power] = combined.get((n_power, m_power), 0) + coefficient
        object.__setattr__(self, "terms", tuple((n, m, c) for (n, m), c in sorted(combined.items()) if c))

    def evaluate(self, n: int, m: int) -> int:
        if min(n, m) < 0:
            raise ValueError("sizes must be nonnegative")
        return sum(c * n ** i * m ** j for i, j, c in self.terms)


@dataclass(frozen=True)
class Candidate:
    id: str
    source: str
    target: str
    counting: str
    scenario: str
    # Objectives and operation/representation units must match exactly.
    objectives: tuple[tuple[str, Polynomial], ...]


def dominance_certificate(better: Candidate, worse: Candidate) -> dict | None:
    if better.scenario != "independent nonnegative n,m":
        return None  # Constrained regions need an additional feasibility proof.
    if (better.source, better.target, better.counting, better.scenario) != (
            worse.source, worse.target, worse.counting, worse.scenario):
        return None
    if tuple(name for name, _ in better.objectives) != tuple(name for name, _ in worse.objectives):
        return None
    differences = []
    strict = False
    for (name, low), (_, high) in zip(better.objectives, worse.objectives):
        terms = {(i, j): c for i, j, c in high.terms}
        for i, j, c in low.terms:
            terms[i, j] = terms.get((i, j), 0) - c
        if any(c < 0 for c in terms.values()):
            return None  # Could still dominate on a constrained region: not proved here.
        strict |= any(c > 0 for c in terms.values())
        differences.append({"objective": name, "worse_minus_better":
                            [(i, j, c) for (i, j), c in sorted(terms.items()) if c]})
    if not strict:
        return None  # Equal costs do not discard distinct structural alternatives.
    return {"better": better.id, "worse": worse.id,
            "domain": "all independent nonnegative n,m; at least one strict case",
            "method": "coefficientwise nonnegative difference", "differences": differences}


def pareto_frontier(candidates: list[Candidate]) -> tuple[list[Candidate], list[dict]]:
    ids = [candidate.id for candidate in candidates]
    if len(set(ids)) != len(ids):
        raise ValueError("candidate IDs must be unique")
    kept, removed = [], []
    for candidate in candidates:
        proof = next((proof for other in candidates if other.id != candidate.id
                      if (proof := dominance_certificate(other, candidate)) is not None), None)
        if proof is None:
            kept.append(candidate)
        else:
            removed.append(proof)
    return kept, removed
