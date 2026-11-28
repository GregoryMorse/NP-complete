"""Direct numeric constructions with explicit witness contracts."""

from np.classic import _reduction, _ilp
from np.families.models import SubsetSum, Knapsack, Partition, width


def sat_sum_data(p):
    k = max(map(len, p.clauses), default=0)
    q = max(0, k - 1).bit_length()
    cap = 1 << q
    base = max(3, k + cap)
    m = len(p.clauses)
    items = []
    for i in range(1, p.nvars + 1):
        for value in (False, True):
            items.append(
                base ** (m + i - 1)
                + sum(
                    sum(x == (i if value else -i) for x in c) * base**j
                    for j, c in enumerate(p.clauses)
                )
            )
    items.extend((1 << b) * base**j for j in range(m) for b in range(q))
    target = sum(base ** (m + i) for i in range(p.nvars)) + cap * sum(
        base**j for j in range(m)
    )
    return tuple(items), target, q, base


def sat_to_subset_sum(p, *, source_id="sat"):
    if source_id == "3sat" and not p.is_3cnf:
        raise ValueError("3SAT width")
    items, target, q, _ = sat_sum_data(p)
    out = SubsetSum(items, target, width(items), width((target,)))

    def encode(w):
        bits = [b == value for b in w for value in (False, True)]
        for clause in p.clauses:
            slack = (1 << q) - sum(w[abs(x) - 1] == (x > 0) for x in clause)
            bits.extend(bool(slack & (1 << i)) for i in range(q))
        return tuple(bits)

    return _reduction(
        "sat_to_subset_sum",
        p,
        out,
        source_id,
        "subset-sum",
        encode,
        lambda w: tuple(w[2 * i + 1] for i in range(p.nvars)),
        source_id=source_id,
    )


def numeric_to_ilp(p, *, source_id):
    if isinstance(p, SubsetSum):
        out = _ilp(
            len(p.items), (p.items, tuple(-a for a in p.items)), (p.target, -p.target)
        )
    elif isinstance(p, Knapsack):
        out = _ilp(
            len(p.weights),
            (p.weights, tuple(-a for a in p.profits)),
            (p.capacity, -p.goal),
        )
    else:
        raise TypeError("subset sum or knapsack required")
    return _reduction(
        "numeric_to_ilp",
        p,
        out,
        source_id,
        "binary-ilp",
        tuple,
        tuple,
        source_id=source_id,
    )


def sum_to_knapsack(p):
    out = Knapsack(
        p.items,
        p.items,
        p.target,
        p.target,
        p.item_bits,
        p.item_bits,
        p.target_bits,
        p.target_bits,
    )
    return _reduction("sum_to_knapsack", p, out, "subset-sum", "knapsack", tuple, tuple)


def sum_partition_data(p):
    """Compatibility data view of the registered plan; flag records zero choices."""
    from np.encodings.partition_forward import partition_plan
    plan=partition_plan(p)
    return plan.items,0 in p.items and plan.mode!='false'


def sum_to_partition(p):
    from np.encodings.partition_forward import partition_plan
    plan=partition_plan(p)
    out=Partition(plan.items,plan.parameters['b_a'])
    return _reduction('sum_to_partition',p,out,'subset-sum','partition',plan.encode,plan.decode)


def sum_to_partition_reference(p):
    """Unregistered, frozen historical comparison; never silently follow default."""
    from np.encodings.partition_forward import reference_plan
    plan=reference_plan(p)
    out=Partition(plan.items,plan.parameters['b_a'])
    return _reduction('sum_to_partition_reference',p,out,'subset-sum','partition',plan.encode,plan.decode)


def partition_to_sum(p):
    from np.encodings.subset_sum import normalize
    if not p.items:
        items, target = (), 0
    elif sum(p.items) % 2:
        items, target = (), 1
    else:
        items, target = p.items[1:], sum(p.items) // 2
    out = normalize(SubsetSum(items, target, p.item_bits, width((target,))))
    return _reduction(
        "partition_to_sum",
        p,
        out,
        "partition",
        "subset-sum",
        lambda w: w[1:] if w else (),
        lambda w: (False,) + w if p.items else (),
    )
