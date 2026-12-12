"""Opt-in MaxSAT endpoints for an exact, fixed CNF prefix.

Every retained clause is required. Applying this rewrite to arbitrary
soft clauses or to a lower score threshold would be unsound.
"""

from dataclasses import replace
from itertools import combinations

from np.encodings.normalization import normalized_clauses
from np.model import CNF
from np.reductions import Reduction
from np.transforms.maxsat import sat_to_maxsat


def minimal_rows(p):
    """Keep distinct inclusion-minimal rows in Lean's signed lexicographic order."""
    rows = {tuple(sorted(row, key=abs)) for row in normalized_clauses(p)}
    if () in rows:
        return ((),)
    kept = []
    for row in sorted(rows, key=len):
        if len(row) <= 3:
            if any(part in rows for k in range(1, len(row)) for part in combinations(row, k)):
                continue
        else:
            # Never enumerate the powerset of an unbounded-width clause.
            literals = frozenset(row)
            if any(r < literals for r in kept):
                continue
        kept.append(frozenset(row))
    return tuple(sorted(tuple(sorted(r, key=abs)) for r in kept))


def build(p, *, source_id='sat', weighted=False, contract='exact'):
    """The decision view uses the exact compiler. Strict mode adds a free tag."""
    if source_id not in ('sat', '3sat') or not isinstance(p, CNF):
        raise ValueError('expected a SAT or 3SAT prefix')
    if source_id == '3sat' and not p.is_3cnf:
        raise ValueError('invalid 3SAT width')
    if contract not in ('exact', 'strict_division'):
        raise ValueError('unknown counting contract')
    strict = contract == 'strict_division'
    tape = CNF(p.nvars + int(strict), minimal_rows(p), p.width_bound)
    suffix = sat_to_maxsat(tape, source_id=source_id, weighted=weighted)
    return Reduction(
        id=f'minimal-rows-{source_id}-{suffix.target_id}-{contract}',
        source_id=source_id, target_id=suffix.target_id, source=p, target=suffix.target,
        counting='constant_factor' if strict else 'bijective', predicted_size=suffix.predicted_size,
        encode=(lambda w: (*w, False)) if strict else tuple,
        decode=(lambda w: tuple(w[:-1])) if strict else tuple,
        encode_tagged=(lambda w, tag: (*w, bool(tag))) if strict else None,
        decode_tagged=(lambda w: (tuple(w[:-1]), int(w[-1]))) if strict else None,
        metadata={'count_factor': 2 if strict else 1},
    )


def through_prefix(prefix, *, weighted=False, contract='exact'):
    if prefix.counting != 'bijective' or prefix.encode is None:
        raise ValueError('expected an exact prefix')
    suffix = build(prefix.target, source_id=prefix.target_id, weighted=weighted, contract=contract)

    def tagged(w, tag):
        return suffix.encode_tagged(prefix.encode(w), tag)

    def untagged(w):
        word, tag = suffix.decode_tagged(w)
        return prefix.decode(word), tag

    return replace(suffix, id=f'{prefix.id}>{suffix.id}', source=prefix.source, source_id=prefix.source_id,
                   encode=lambda w: suffix.encode(prefix.encode(w)), decode=lambda w: prefix.decode(suffix.decode(w)),
                   encode_tagged=tagged if suffix.encode_tagged else None,
                   decode_tagged=untagged if suffix.decode_tagged else None)


def consumers(data, catalogue):
    """Return the direct and composed exact prefixes whose last step can be replaced."""
    from np.routing import certified_primitive
    from .routes import STEPS

    selected = set(data['frontier']['implemented_problem_ids'])
    entries = {item['id']: item for item in data['implementations']}
    valid = {}
    for key, (source, target, fn, options, _) in STEPS.items():
        entry = entries.get(key)
        if (entry and certified_primitive(entry) and {source, target} <= selected
                and (entry['source'], entry['target'], entry['function'], entry.get('options'))
                == (source, target, fn, options)):
            valid[key] = (source, target)
            yield dict(id=key, source=source, target=target, suffix=key, prefix=[])
    for route in catalogue['routes']:
        steps = route['steps']
        if (route['counting'] != 'bijective' or route['source'] not in selected
                or not steps or steps[-1] not in valid):
            continue
        relation = route['source']
        for key in steps[:-1]:
            entry = entries.get(key)
            if not entry or not certified_primitive(entry) or entry['source'] != relation:
                break
            relation = entry['target']
        else:
            if (relation, route['target']) == valid[steps[-1]]:
                yield dict(id=route['id'], source=route['source'], target=route['target'],
                           prefix=steps[:-1], suffix=steps[-1])
