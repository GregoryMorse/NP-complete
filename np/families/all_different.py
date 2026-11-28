"""Exact matching supports for an all-different constraint.

This uses augmenting paths and conditional matching, not the faster SCC
implementation of Regin's filter. Values are bit positions.
"""


def matching(domains, forced=None):
    domains = tuple(domains)
    if any(not d for d in domains):
        return None
    owner = {}
    locked = None
    if forced is not None:
        locked, value = forced
        if not domains[locked] & (1 << value):
            return None
        owner[value] = locked

    def augment(v, seen):
        options = domains[v]
        while options:
            bit = options & -options
            options ^= bit
            a = bit.bit_length() - 1
            if a in seen:
                continue
            seen.add(a)
            previous = owner.get(a)
            if previous is None or previous != locked and augment(previous, seen):
                owner[a] = v
                return True
        return False

    for v in sorted(range(len(domains)), key=lambda i: (domains[i].bit_count(), i)):
        if v != locked and not augment(v, set()):
            return None
    result = [None] * len(domains)
    for a, v in owner.items():
        result[v] = a
    return tuple(result)


def supported_domains(domains):
    domains = tuple(domains)
    witness = matching(domains)
    if witness is None:
        return None
    # Disjoint domains cannot compete for a value.
    union = 0
    disjoint = True
    for d in domains:
        disjoint &= not bool(union & d)
        union |= d
    if disjoint:
        return domains
    supported = []
    for v, d in enumerate(domains):
        keep = 1 << witness[v]
        options = d & ~keep
        while options:
            bit = options & -options
            options ^= bit
            a = bit.bit_length() - 1
            if matching(domains, (v, a)) is not None:
                keep |= bit
        supported.append(keep)
    return tuple(supported)
