"""Compare the uniform and mixed-radix SAT routes at their final numeric endpoints."""

from dataclasses import dataclass, replace

from np.families.common import Profile
from np.families.numeric import Partition
from np.reductions import Reduction
from np.transforms.numeric import sat_to_subset_sum, sum_to_knapsack, sum_to_partition

from .mixed_radix import make_plan


RECIPES = ('uniform', 'mixed')
OBJECTIVES = {
    'subset-sum': ('n', 'b_a', 'b_T', 'integer_payload_bits'),
    'knapsack': ('n', 'b_w', 'b_p', 'b_W', 'b_P', 'integer_payload_bits'),
    'partition': ('n', 'b_a', 'integer_payload_bits'),
}


def _phase(word):
    return int(bool(word and word[0]))


def _orient(word, tag):
    return tuple(not bit for bit in word) if tag else word


@dataclass(frozen=True)
class OrientedPartition(Profile):
    canonical: Partition

    @property
    def parameters(self):
        return dict(self.canonical.parameters, complementation='both_orientations')

    def accepts(self, word):
        if not isinstance(word, tuple) or any(type(bit) is not bool for bit in word):
            return False
        return self.canonical.accepts(_orient(word, _phase(word)))


def build(cnf, endpoint, recipe='mixed', *, source_id='sat'):
    """Return a checked ordinary or tagged codec for an explicit positional route."""
    if source_id not in ('sat', '3sat') or (source_id == '3sat' and not cnf.is_3cnf):
        raise ValueError('invalid SAT source relation')
    if recipe == 'uniform':
        first = sat_to_subset_sum(cnf, source_id=source_id)
    elif recipe == 'mixed':
        first = make_plan(cnf)
    else:
        raise ValueError('unknown positional recipe')
    tail = {
        'subset-sum': None,
        'knapsack': sum_to_knapsack,
        'partition': sum_to_partition,
        'oriented-partition': sum_to_partition,
    }[endpoint]
    suffix = tail(first.target) if tail else None
    canonical = suffix.target if suffix else first.target

    def forward(w):
        if not cnf.accepts(w):
            raise ValueError('invalid source witness')
        image = first.encode(w)
        return suffix.encode(image) if suffix else image

    def backward(w):
        if not canonical.accepts(w):
            raise ValueError('invalid target witness')
        original = first.decode(suffix.decode(w) if suffix else w)
        if forward(original) != w:
            raise AssertionError('target witness failed reconstruction')
        return original

    identifier = f'{recipe}:{source_id}:{endpoint}'
    if endpoint != 'oriented-partition':
        return Reduction(identifier, source_id, endpoint, cnf, canonical,
                         'bijective', canonical.size, backward, forward)
    target = OrientedPartition(canonical)
    factor = 2 if canonical.items else 1

    def encode_tagged(w, tag):
        return _orient(forward(w), tag)

    def decode_tagged(w):
        if not target.accepts(w):
            raise ValueError('invalid oriented witness')
        phase = _phase(w)
        return backward(_orient(w, phase)), phase

    return Reduction(identifier, source_id, endpoint, cnf, target, 'constant_factor', target.size,
                     lambda w: decode_tagged(w)[0], forward, {'count_factor': factor},
                     encode_tagged, decode_tagged)


def vector(endpoint, target):
    keys = OBJECTIVES['partition' if endpoint == 'oriented-partition' else endpoint]
    parameters = target.parameters
    return tuple(parameters[key] for key in keys)


def route_frontier(cnf, endpoint, *, source_id='sat'):
    """Compare item counts, declared bit widths, and final payload, retaining ties."""
    built = {recipe: build(cnf, endpoint, recipe, source_id=source_id) for recipe in RECIPES}
    sizes = {recipe: vector(endpoint, route.target) for recipe, route in built.items()}
    return {recipe: route for recipe, route in built.items() if not any(
        other != sizes[recipe] and all(x <= y for x, y in zip(other, sizes[recipe], strict=True))
        for other in sizes.values()
    )}


def through_prefix(prefix, endpoint, recipe='mixed'):
    """Keep the supplied exact CNF prefix and substitute the chosen numeric suffix."""
    if prefix.counting != 'bijective' or prefix.encode is None:
        raise ValueError('the prefix must be bijective')
    suffix = build(prefix.target, endpoint, recipe, source_id=prefix.target_id)

    def tagged(w, tag):
        return suffix.encode_tagged(prefix.encode(w), tag)

    def untagged(w):
        intermediate, tag = suffix.decode_tagged(w)
        return prefix.decode(intermediate), tag

    return replace(suffix, id=f'{prefix.id}>{suffix.id}', source_id=prefix.source_id, source=prefix.source,
                   encode=lambda w: suffix.encode(prefix.encode(w)), decode=lambda w: prefix.decode(suffix.decode(w)),
                   encode_tagged=tagged if suffix.encode_tagged else None,
                   decode_tagged=untagged if suffix.decode_tagged else None)


def registered_consumers(definitions, catalogue):
    """Locate ranked exact routes with a replaceable final positional SAT stage."""
    selected = set(definitions['frontier']['implemented_problem_ids'])
    sum_ids = {'K25-sum-sat': 'sat', 'K25-sum-3sat': '3sat'}
    suffixes = {'subset-sum': (), 'knapsack': ('K25-sum-knapsack',), 'partition': ('K25-sum-partition',)}
    for row in catalogue['routes']:
        start, end = row['source'], row['target']
        if row['counting'] != 'bijective' or start not in selected or end not in selected or end not in suffixes:
            continue
        steps = tuple(row['steps'])
        tail = suffixes[end]
        for key, width in sum_ids.items():
            end_steps = (key, *tail)
            if steps[-len(end_steps):] == end_steps:
                yield dict(id=row['id'], source=start, target=end, width=width,
                           prefix=list(steps[:-len(end_steps)]))
