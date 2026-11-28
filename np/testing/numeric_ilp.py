"""Finite numeric boundaries; source truth and fields use independent arithmetic."""
from itertools import product

from np.classic import signed_bits
from np.families.numeric import SubsetSum, Knapsack
from np.transforms.numeric import numeric_to_ilp, sum_to_knapsack


def width(values):
    return max(1, max(values, default=0).bit_length())


def cases():
    result = []

    def add(kind, upper, lower, ceiling, floor, label, padding=0):
        upper, lower = list(upper), list(lower)
        bits = ([width(upper), width([ceiling])] if kind == 'sum' else
                [width(upper), width(lower), width([ceiling]), width([floor])])
        result.append(dict(id=f'numeric/{len(result):04d}', kind=kind, upper=upper,
                           lower=lower, ceiling=ceiling, floor=floor,
                           bits=[b + padding for b in bits], label=label))

    for n in range(4):
        for items in product(range(3), repeat=n):
            for target in range(sum(items) + 2):
                add('sum', items, items, target, target, 'complete-small-sum')
    for n in range(3):
        for weights in product(range(3), repeat=n):
            for profits in product(range(3), repeat=n):
                for capacity in range(sum(weights) + 2):
                    for goal in range(sum(profits) + 2):
                        add('knapsack', weights, profits, capacity, goal, 'complete-small-knapsack')
    for items in ((), (0,), (0, 0, 0), (1, 1), (0, 2, 2), (1, 2, 4)):
        for target in (0, sum(items), sum(items) + 1):
            add('sum', items, items, target, target, 'padded-input-fields', padding=17)
    for exponent in (7, 8, 31, 63, 127, 128):
        edge = 1 << exponent
        for target in (edge - 1, edge, edge + 1):
            add('sum', (0, edge - 1, edge), (0, edge - 1, edge), target, target, 'wide-power-boundary')
            add('knapsack', (0, edge, edge - 1), (edge, 0, edge - 1),
                target, target, 'wide-power-boundary', padding=2)
    return result


def native(case, route):
    c = case
    if c['kind'] == 'sum':
        p = SubsetSum(c['upper'], c['ceiling'], *c['bits'])
        reduction = (numeric_to_ilp(p, source_id='subset-sum') if route == 'ilp'
                     else sum_to_knapsack(p))
    else:
        if route != 'ilp':
            raise AssertionError('Only sum has a direct knapsack route')
        p = Knapsack(c['upper'], c['lower'], c['ceiling'], c['floor'], *c['bits'])
        reduction = numeric_to_ilp(p, source_id='knapsack')
    return p, reduction


def truth(case, bits):
    upper = sum(a for a, b in zip(case['upper'], bits) if b)
    lower = sum(a for a, b in zip(case['lower'], bits) if b)
    return upper <= case['ceiling'] and case['floor'] <= lower


def parameters(case, route):
    n = len(case['upper'])
    if route == 'knapsack':
        return dict(n=n, weights=case['upper'], profits=case['upper'],
                    capacity=case['ceiling'], goal=case['ceiling'],
                    bits=[case['bits'][0]] * 2 + [case['bits'][1]] * 2)
    matrix = [case['upper'], [-a for a in case['lower']]]
    rhs = [case['ceiling'], -case['floor']]
    # Independent two's-complement field calculation, including -1 and zero.
    def signed_width(values):
        return max([1] + [(z if z >= 0 else -z - 1).bit_length() + 1 for z in values])
    coefficient_bits = signed_width([a for row in matrix for a in row])
    rhs_bits = signed_width(rhs)
    assert coefficient_bits == signed_bits(a for row in matrix for a in row)
    return dict(n=n, matrix=matrix, rhs=rhs, coefficient_bits=coefficient_bits,
                rhs_bits=rhs_bits, nonzeros=sum(a != 0 for row in matrix for a in row),
                payload_bits=2 * n * coefficient_bits + 2 * rhs_bits)
