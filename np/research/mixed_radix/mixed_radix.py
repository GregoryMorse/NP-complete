"""Exact mixed-radix SAT arithmetic prototype for comparison with the registry."""

from dataclasses import dataclass

from np.families.numeric import SubsetSum


@dataclass(frozen=True)
class ClauseDigit:
    place: int
    slack_bits: int

    @property
    def capacity(self):
        return 1 << self.slack_bits


@dataclass(frozen=True)
class MixedPlan:
    target: SubsetSum
    nvars: int
    clauses: tuple
    digits: tuple

    def encode(self, witness):
        output = [selected == side for selected in witness for side in (False, True)]
        for row, digit in zip(self.clauses, self.digits):
            satisfied = sum(witness[abs(lit)-1] == (lit > 0) for lit in row)
            slack = digit.capacity - satisfied
            output.extend(bool(slack & (1 << bit)) for bit in range(digit.slack_bits))
        return tuple(output)

    def decode(self, witness):
        return tuple(witness[2*i+1] for i in range(self.nvars))


def make_plan(cnf):
    choice_items = [0]*(2*cnf.nvars)
    slack_items = []
    digits = []
    place = 1
    target = 0
    for row in cnf.clauses:
        width = len(row)
        digit = ClauseDigit(place, max(0, width-1).bit_length())
        digits.append(digit)
        target += digit.capacity*place
        for literal in row:
            index = 2*(abs(literal)-1) + int(literal > 0)
            choice_items[index] += place
        slack_items.extend(place << bit for bit in range(digit.slack_bits))
        place *= max(digit.capacity+1, width+digit.capacity)
    for i in range(cnf.nvars):
        choice_items[2*i] += place
        choice_items[2*i+1] += place
        target += place
        place *= 3
    items = tuple(choice_items + slack_items)
    return MixedPlan(SubsetSum(items, target, max(1, max(items, default=0).bit_length()),
                               max(1, target.bit_length())),
                     cnf.nvars, cnf.clauses, tuple(digits))
