"""Unbounded-constraint-count representability inside a finite slot template.

Enumerate witness choices instead of constraint subsets. For a fixed set of
required witnesses, the strongest allowed formula contains every constraint
true on them. If that formula admits a forbidden witness, no weaker subset
can repair it. Completion of this search proves whole-template infeasibility.
"""
import time
from itertools import combinations
from .spec import boundary_masks, full_mask, semantic_catalog, valid


def representation_search(spec, *, max_nodes=2_000_000, seconds=30.0):
    if type(max_nodes) is not int or max_nodes < 1 or not 0 < seconds <= 3600:
        raise ValueError('bounded positive resources required')
    masks = boundary_masks(spec)
    positive = tuple(m for wanted,m in zip(spec.relation,masks) if wanted)
    if len(positive) > 64:
        raise ValueError('at most 64 positive boundary rows in this proof backend')
    started = time.monotonic()
    full = full_mask(spec)
    entries = semantic_catalog(spec)
    negative = full ^ sum(positive)
    required = 1 if spec.contract == 'decision' else spec.factor
    nodes = 0

    def bits(mask):
        while mask:
            bit = mask & -mask
            mask ^= bit
            yield bit

    choices = tuple(tuple(bits(mask)) for mask in positive)
    all_eligible = (1 << len(entries)) - 1
    support = {bit: sum(1 << i for i, (_, killed) in enumerate(entries) if not killed & bit)
               for group in choices for bit in group}

    def visit(depth, eligible):
        nonlocal nodes
        nodes += 1
        if nodes > max_nodes or time.monotonic()-started > seconds:
            raise TimeoutError
        killed = 0
        for bit in bits(eligible):
            killed |= entries[bit.bit_length()-1][1]
        live = full & ~killed
        # Further witness choices can only remove eligible constraints and
        # therefore add models. A surviving forbidden model cannot disappear.
        if live & negative:
            return None
        if spec.contract != 'decision' and any((live & m).bit_count() > required for m in positive):
            return None
        if depth == len(choices):
            counts = tuple((live & m).bit_count() for m in masks)
            if not valid(spec, counts):
                raise AssertionError('saturated witness selection lost required models')
            return tuple(entries[bit.bit_length()-1][0] for bit in bits(eligible))
        for selection in combinations(choices[depth], required):
            updated = eligible
            for bit in selection:
                updated &= support[bit]
            found = visit(depth+1, updated)
            if found is not None:
                return found
        return None

    try:
        answer = visit(0, all_eligible)
    except TimeoutError:
        return dict(status='incomplete', nodes=nodes,
                    elapsed_seconds=time.monotonic()-started)
    result = dict(status='representable' if answer is not None else 'infeasible_entire_template',
                  nodes=nodes, elapsed_seconds=time.monotonic()-started,
                  semantic_constraints=len(entries), constraint_count_bound=None)
    if answer is not None:
        # Delete redundant constraints, retaining an upper bound, not a claim
        # that this greedy irredundant formula is cardinality-minimum.
        from .spec import fibers
        answer = list(answer)
        for i in range(len(answer)-1, -1, -1):
            trial = answer[:i]+answer[i+1:]
            if valid(spec, fibers(spec,trial)):
                answer = trial
        result['clauses'] = tuple(answer)
    return result


def certify_unrepresentable(spec, *, max_nodes=2_000_000, seconds=30.0):
    from .exact import digest
    lower = representation_search(spec,max_nodes=max_nodes,seconds=seconds)
    if lower['status'] != 'infeasible_entire_template':
        raise ValueError('whole-template infeasibility not established')
    return dict(schema_version=1,kind='boolean_representation_infeasible_v1',
                specification=spec.json(),specification_sha256=digest(spec.json()),
                independently_proven=True,global_reduction_optimality=False,
                lower_bound=lower,
                scope='Every constraint subset at these fixed slots, family, decoder and witness domain; no bound on number of constraints.')
