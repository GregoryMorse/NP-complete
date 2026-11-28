"""Direct constructions with explicit counting contracts and exact size maps.

See REDUCTIONS.md R01-R03. No global optimality claim is made.
"""

from dataclasses import dataclass
from typing import Callable, Literal, Protocol

from .model import Assignment, CNF, CNFSize, Clause

CountingContract = Literal["bijective", "constant_factor", "decision_only"]


class WitnessProblem(Protocol):
    @property
    def size(self) -> object: ...
    def accepts(self, witness: tuple) -> bool: ...


@dataclass(frozen=True)
class Reduction:
    id: str
    source_id: str
    target_id: str
    source: WitnessProblem
    target: WitnessProblem
    counting: CountingContract
    predicted_size: object
    decode: Callable[[tuple], tuple]
    encode: Callable[[tuple], tuple] | None
    metadata: dict | None = None
    encode_tagged: Callable[[tuple, int], tuple] | None = None
    decode_tagged: Callable[[tuple], tuple[tuple, int]] | None = None


def count_factor(reduction):
    """Return the proved uniform fiber, never infer one from sample counts."""
    if reduction.counting == 'bijective':return 1
    factor=(reduction.metadata or {}).get('count_factor')
    if reduction.counting != 'constant_factor' or type(factor) is not int or factor<1:
        raise ValueError('no certified uniform counting factor')
    return factor


def recover_count(reduction,target_count):
    factor=count_factor(reduction)
    if type(target_count) is not int or target_count<0 or target_count % factor:
        raise ValueError('target count must be nonnegative and divisible by the certified factor')
    return target_count//factor


def has_tagged_witnesses(reduction):
    """Whether an explicit product codec is available (unit tags are automatic)."""
    if reduction.encode_tagged is not None or reduction.decode_tagged is not None:
        return (reduction.counting in ('bijective', 'constant_factor')
                and reduction.encode_tagged is not None and reduction.decode_tagged is not None)
    return reduction.counting == 'bijective' and reduction.encode is not None


def encode_with_tag(reduction, witness, tag=0):
    """Encode source x Fin(factor); never search the target witness space."""
    factor = count_factor(reduction)
    if not has_tagged_witnesses(reduction):
        raise ValueError('no complete tagged witness codec')
    if type(tag) is not int or not 0 <= tag < factor:
        raise ValueError('tag must be an integer in 0..factor-1')
    if not reduction.source.accepts(witness):
        raise ValueError('invalid source witness')
    if reduction.encode_tagged is not None:
        result = reduction.encode_tagged(witness, tag)
    elif reduction.counting == 'bijective' and reduction.encode is not None:
        result = reduction.encode(witness)
    else:
        raise ValueError('no explicit tagged witness encoder')
    if not reduction.target.accepts(result):
        raise AssertionError('tagged encoder produced an invalid target witness')
    return result


def decode_with_tag(reduction, witness):
    """Recover the source witness and its reconstruction tag."""
    factor = count_factor(reduction)
    if not has_tagged_witnesses(reduction):
        raise ValueError('no complete tagged witness codec')
    if not reduction.target.accepts(witness):
        raise ValueError('invalid target witness')
    if reduction.decode_tagged is not None:
        result = reduction.decode_tagged(witness)
    elif reduction.counting == 'bijective' and reduction.encode is not None:
        result = (reduction.decode(witness), 0)
    else:
        raise ValueError('no explicit tagged witness decoder')
    if not isinstance(result, tuple) or len(result) != 2:
        raise AssertionError('tagged decoder must return a source/tag pair')
    source, tag = result
    if (not reduction.source.accepts(source) or type(tag) is not int
            or not 0 <= tag < factor):
        raise AssertionError('tagged decoder produced an invalid source/tag pair')
    return result


def identity(problem: CNF, *, problem_id: str = "sat") -> Reduction:
    if problem_id not in ("sat", "3sat"):
        raise ValueError("unknown problem ID")
    if problem_id == "3sat" and not problem.is_3cnf:
        raise ValueError("3sat requires clauses of width at most three")

    def checked(witness: Assignment) -> Assignment:
        if not problem.accepts(witness):
            raise ValueError("expected a satisfying full assignment")
        return tuple(witness)

    return Reduction("R01", problem_id, problem_id, problem, problem,
                     "bijective", problem.size, checked, checked)


def threecnf_to_cnf(problem: CNF) -> Reduction:
    reduction = identity(problem, problem_id="3sat")
    return Reduction("R03", "3sat", "sat", problem, problem, "bijective",
                     problem.size, reduction.decode, reduction.encode)


def cnf_to_3cnf(problem: CNF, *, parsimonious: bool = True) -> Reduction:
    """Split long clauses; optionally define every auxiliary prefix by iff.

    z_i is the OR of the prefix through the next literal. For each long
    clause of width w introduce w-3 auxiliaries. The decision variant retains
    only the forward chain clauses, allowing multiple extensions.
    """
    output: list[Clause] = []
    gates: list[tuple[int, int, int]] = []
    next_var = problem.nvars + 1
    for clause in problem.clauses:
        if len(clause) <= 3:
            output.append(clause)
            continue
        prefix = clause[0]
        for literal in clause[1:-2]:
            auxiliary = next_var
            next_var += 1
            output.append((prefix, literal, -auxiliary))
            if parsimonious:
                output.extend(((-prefix, auxiliary), (-literal, auxiliary)))
            gates.append((prefix, literal, auxiliary))
            prefix = auxiliary
        output.append((prefix, clause[-2], clause[-1]))
    target = CNF(next_var - 1, tuple(output))
    excess = sum(max(0, len(c) - 3) for c in problem.clauses)
    size = problem.size
    predicted = CNFSize(size.variables + excess,
                        size.clauses + (3 if parsimonious else 1) * excess,
                        size.literals + (6 if parsimonious else 2) * excess)

    def decode(witness: Assignment) -> Assignment:
        if not target.accepts(witness):
            raise ValueError("expected a satisfying target assignment")
        original = tuple(witness[:problem.nvars])
        if not problem.accepts(original):
            raise AssertionError("invalid decoded witness")
        return original

    def encode(witness: Assignment) -> Assignment:
        if not problem.accepts(witness):
            raise ValueError("expected a satisfying source assignment")
        values = list(witness)
        for left, right, auxiliary in gates:
            a = values[abs(left) - 1] == (left > 0)
            b = values[abs(right) - 1] == (right > 0)
            assert auxiliary == len(values) + 1
            values.append(a or b)
        return tuple(values)

    return Reduction("R02P" if parsimonious else "R02D", "sat", "3sat", problem,
                     target, "bijective" if parsimonious else "decision_only",
                     predicted, decode, encode if parsimonious else None)
